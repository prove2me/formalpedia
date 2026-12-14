-- Prove2me | Theorems.hex_66.hex_46.Thm_CatalyticNC2_pivotOp_unfold
-- name    : CatalyticNC2.pivotOp_unfold
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T09:38:18.370098+00:00
-- url     : https://prove2.me/theorems/6646d888-e8e5-5f07-b1e8-b5640048221c
-- title:
--   The pivot operator as a single sum over junction states
-- statement:
--   This writes each term of the pivot operator as one sum over the states at its junction cuts.
--
--   Let $M_0,\dots,M_{w-1}$ be $W\times W$ matrices over $\mathbb{F}_2$, let $x_0,\dots,x_{2k}$ be a listing of a set $X$ of positions without repetition, with child arcs $B_q=\{x_{q+1},\dots,x_{q+k}\}$, and let the masks $Y_B$ depend only on the boundary states of their sets. Then for every cut state $s$,
--
--   $$A_X(Y)(s)=\sum_{q=0}^{2k}\ \sum_{t}\ Y_{B_q}(t)\cdot M_{x_q}\bigl(t_{x_q},t_{x_q+1}\bigr)\cdot Y_{B_{q+k}}(t),$$
--
--   where the inner sum is over all cut states $t$ that agree with $s$ outside the junction cuts of the three pieces $B_q$, $\{x_q\}$, $B_{q+k}$: the cuts with one neighbouring position in one piece and the other neighbouring position in a different piece.
--
--   This is the form in which a program evaluates the pivot operator: for each pivot it enumerates the states at the junction cuts and reads two mask bits and one matrix entry per term.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 6, Section 3, paragraph "The pivot operator" (each pivot term sums over its internal junctions)

import Mathlib
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables

namespace CatalyticNC2

theorem pivotOp_unfold {w W : ℕ} (M : Fin w → Matrix (Fin W) (Fin W) (ZMod 2))
    (X : Finset (Fin w)) (k : ℕ)
    (σ : ℕ → Fin w) (hσ : Set.BijOn σ (Finset.range (2 * k + 1)) X)
    (Y : Finset (Fin w) → Table w W) (hY : ∀ B, LivesOn (Y B) B) (s : CutStates w W) :
    pivotOp M σ k Y s =
      ∑ q ∈ Finset.range (2 * k + 1),
        sumOver
          (junctionCuts (childArc σ (2 * k + 1) k q) {σ q} ∪
            junctionCuts (childArc σ (2 * k + 1) k q ∪ {σ q})
              (childArc σ (2 * k + 1) k (q + k)))
          s
          (fun t =>
            Y (childArc σ (2 * k + 1) k q) t * M (σ q) (t (σ q).castSucc) (t (σ q).succ) *
              Y (childArc σ (2 * k + 1) k (q + k)) t) := by sorry

end CatalyticNC2
