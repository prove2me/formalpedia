-- Prove2me | Theorems.hex_7b.hex_36.Thm_MindUploadingTheory_replacement_order_error
-- name    : MindUploadingTheory.replacement_order_error
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T17:55:20.098328+00:00
-- url     : https://prove2.me/theorems/7b363cca-da52-5e59-a741-33d9abc4f7ae
-- title:
--   Finite adjacent-exchange budgets bound replacement-order error
-- statement:
--   For nonexpansive replacement maps with uniform nonnegative pairwise commutator budgets, the distance between composites connected by N specified adjacent exchanges is at most the sum of their budgets.
-- source:
--   MUT-C16-L2, https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU/edit?tab=t.vhhkqh9qi58k#heading=h.v37zbm55qlbx

import Definitions.hex_d0.hex_13.Def_MUT_ReplacementWords
open scoped BigOperators

namespace MindUploadingTheory

theorem replacement_order_error {X I : Type} [MetricSpace X]
    (R : I → X → X) (κ : I → I → ℝ)
    (hnonexp : ∀ i x y, dist (R i x) (R i y) ≤ dist x y)
    (hκ : ∀ i j, 0 ≤ κ i j)
    (hcomm : ∀ i j x, dist (R i (R j x)) (R j (R i x)) ≤ κ i j)
    (words : ℕ → List I) (N : ℕ) (left right : Fin N → I)
    (hsteps : ∀ t : Fin N,
      replacementSwap (words t.val) (words (t.val + 1)) (left t) (right t))
    (x : X) :
    dist (replacementEval R (words 0) x)
      (replacementEval R (words N) x) ≤
        ∑ t : Fin N, κ (left t) (right t) := by sorry

end MindUploadingTheory
