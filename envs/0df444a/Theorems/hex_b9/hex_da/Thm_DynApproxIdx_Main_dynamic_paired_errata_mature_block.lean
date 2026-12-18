-- Prove2me | Theorems.hex_b9.hex_da.Thm_DynApproxIdx_Main_dynamic_paired_errata_mature_block
-- name    : DynApproxIdx.Main.dynamic_paired_errata_mature_block
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-17T23:24:47.708118+00:00
-- url     : https://prove2.me/theorems/b9daa8f2-0363-518b-b659-ff8720c04f0f
-- title:
--   A mature paired errata block finishes its build and legally deletes its crossed points
-- statement:
--   Fix a positive-level dyadic block selected by the delayed cover of an insertion and deletion history. The block has at most its dyadic capacity of immutable records. Each record gives static terminal rank lists on the left and right. Assume a resumable static constructor finishes within its per-insertion quota times the block capacity, stays finished under extra steps, and initially indexes all crossed terminal points. Assume the block's projected record deletions during and after catch-up are legal. Then the construction finishes on the scheduled insertion ticks and the pending queue is empty at the end of catch-up and after later operations. The concatenated catch-up and later point deletion log is legal from the constructor's output. Executing it leaves precisely the crossed points belonging to block records with no deletion in the history.
-- source:
--   Charalampopoulos, Ellert, and Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, Sections 7.1 and 7.2. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf

import Definitions.hex_2a.hex_ca.Def_DynApproxIdx_Main_DynamicPairedErrataReduction

open DynApproxIdx.Main
open DynApproxIdx.Main.ErrataRebuild
open DynApproxIdx.Main.DelayedDyadicCover
open DynApproxIdx.Main.PairedStaticRectangles

theorem DynApproxIdx.Main.dynamic_paired_errata_mature_block {Builder : Type}
    (advance : Builder → Builder) (finished : Builder → Prop)
    (stable : ∀ s, finished s → finished (advance s)) (output : Builder → Set ℕ)
    (quota : ℕ) (start : Builder) (members : Finset ℕ) (b : Block)
    (left right : Ranks) (history : List Action)
    (chosen : b ∈ cover (ticks history)) (positiveLevel : b.1 ≠ 0)
    (fits : members.card ≤ size b.1)
    (work : ∃ w ≤ quota * size b.1, finished (advance^[w] start))
    (constructed : ∀ s, finished s →
      output s = livePoints (points members.toList left right) (members : Set ℕ))
    (legalReplay : Valid (replayStart members b history) (replayActions members b history))
    (legalLater : Valid
      (run (replayStart members b history) (replayActions members b history))
      (directAfterReplay members b history)) :
    let pts := points members.toList left right
    let built := buildDuring advance quota start (phaseActions b 1 history)
    let initialState := replayStart members b history
    let during := replayActions members b history
    let later := directAfterReplay members b history
    let reconciled := run initialState during
    let finalState := run reconciled later
    let ops := pointOpLog pts initialState during ++ pointOpLog pts reconciled later
    finished built ∧ reconciled.pending = [] ∧ finalState.pending = [] ∧
      finalState.physical = members \ erased history ∧
      RRValidFrom (output built) ops ∧
      ops.foldl (fun S o => o.apply S) (output built) =
        livePoints pts ((members \ erased history : Finset ℕ) : Set ℕ) := by sorry
