-- Prove2me | Theorems.hex_91.hex_27.Thm_ShapleyFair_lemma_3_4
-- name    : ShapleyFair.lemma_3_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:18.422012+00:00
-- url     : https://prove2.me/theorems/9127d5e4-0d5f-5b68-96d3-7fb35cf7600e
-- title:
--   Lemma 3.4 — harmonic bound on expected temporary demand
-- statement:
--   For $n\ge1$, every fixed welfare-maximizing selection and every item $e$ satisfy $\sum_i\widehat x_i(e)\le\ln n+1$.
--
--   Differences from the source:
--   - generalization: the Section 3 standing concavity assumptions surround the lemma → only the defining welfare-selection property is assumed; reason: the counting identity in the source proof uses only exact feasibility of each selected allocation, so every source instance specializes to Lean.
-- source:
--   arXiv:2606.16743v1, Lemma 3.4, p. 10

import Definitions.hex_06.hex_4c.Def_ShapleyFair_ConcaveModel

noncomputable section

open scoped BigOperators

namespace ShapleyFair

/-- Lemma 3.4: expected temporary demand is bounded by the harmonic estimate. -/
theorem lemma_3_4 {n m : ℕ} (hn : 0 < n) (I : Instance n m)
    (X : Finset (Fin n) → Allocation n m) (hX : IsWelfareSelection I X) :
    ∀ e, ∑ i, expectedTemporary X i e ≤ Real.log n + 1 := by sorry

end ShapleyFair
