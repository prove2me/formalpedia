-- Prove2me | Theorems.hex_5e.hex_6a.Thm_NodeStableProj_Main_prog_size_stage
-- name    : NodeStableProj.Main.prog_size_stage
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T19:45:39.97688+00:00
-- url     : https://prove2.me/theorems/5e6a4557-4315-540d-a6e4-fa64fd2a1b4c
-- title:
--   Release program: the size estimate stage computes N = max(1, n + k) with k sampled by inversion
-- statement:
--   Let `P` contain the preamble blocks (`Parts P`), `ε > 0`, `0 < δ < 1`, `n = |vs|`, `m = |es|`, `B = sizeB (ε/2) (δ/2) = ⌈(2/ε)·log(8/δ)⌉`, and `N = max(1, n + k)` where `k = sampK (ε/2) B (t 0)` is the index in `{0,…,2B}` obtained by inverting the weights `exp(−(ε/2)|k−B|)` at the first tape value. From the initial state of the release program on `D, ε, δ, (vs, es)`, within `27(2B+1) + 50` steps the machine reaches position 57 with the real memory and integer memory of the input, tape cursor 1, real registers satisfying `Rg ε δ` and pointers satisfying `PgA D n m N`.
-- source:
--   Theorem 3.5, Lemma B.1 and Appendices B and C of "Node Differential Privacy via Node-Stable Graph Projections" (STOC 2027 submission 1257), pp. 12, 30-35, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1257.pdf

import Mathlib
import Definitions.hex_5a.hex_84.Def_NodeStableProj_Main_ReleaseProgWrap

open MeasureTheory SmaleNinth NodeStableProj.Release
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE
open NodeStableProj.ReleaseProg5

namespace NodeStableProj.Main

theorem prog_size_stage {P : Program} {t : ℕ → unitInterval}
    (hP : Parts P) (D : ℕ) (ε δ : ℝ) (vs : List ℕ) (es : List (ℕ × ℕ))
    (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1) (B n m N : ℕ) (hn : vs.length = n)
    (hm : es.length = m) (hB : B = sizeB (ε / 2) (δ / 2))
    (hN : N = max 1 (n + sampK (ε / 2) B (t 0))) :
    To P t (27 * (2 * B + 1) + 50) (releaseInit D ε δ vs es)
      (fun st => ∃ R Pt, st = mk 57 R Pt (M2 ε δ) (I0f (inL D vs es)) 1 ∧ Rg ε δ R ∧
        PgA D n m N Pt) := by sorry

end NodeStableProj.Main
