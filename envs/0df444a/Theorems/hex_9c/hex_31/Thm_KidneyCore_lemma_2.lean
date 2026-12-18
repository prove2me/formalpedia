-- Prove2me | Theorems.hex_9c.hex_31.Thm_KidneyCore_lemma_2
-- name    : KidneyCore.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:13.122554+00:00
-- url     : https://prove2.me/theorems/9c31ec89-5320-560f-b0c9-9bebaf6bf6d3
-- title:
--   Lemma 2 — Rounding Lemma
-- statement:
--   Every finite (well-formed) partition exchange economy has a feasible fractional exchange $y^*$ such that, for every finite designer-donor augmentation and every integral exchange in it, meeting each organization's floored $y^*$-utility is sufficient for supplemented-core stability.
--
--   Differences from the source: none.
-- source:
--   arXiv:2602.10725v2, Lemma 2

import Definitions.hex_e6.hex_a0.Def_KidneyCore_FractionalExchange
import Definitions.hex_c3.hex_dc.Def_KidneyCore_Augmentation

namespace KidneyCore

/-- Lemma 2 (Rounding Lemma), arXiv:2602.10725v2, pp. 9–10. -/
theorem lemma_2 {Org V : Type*} [Fintype Org] [Fintype V]
    (E : Economy Org V) (hE : E.WellFormed) :
    ∃ y : FractionalExchange E.graph, y.IsFeasible ∧
      ∀ (k : ℕ) (A : Augmentation (D := Fin k) E) (X : Exchange A.graph),
        (∀ i, y.utilityFloor E i ≤ augmentedUtility E A X i) →
          InSupplementedCore E A X := by sorry

end KidneyCore
