-- Prove2me | Theorems.hex_cf.hex_c7.Thm_ShapleyFair_lemma_3_3
-- name    : ShapleyFair.lemma_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:14.766592+00:00
-- url     : https://prove2.me/theorems/cfc7063c-4e2c-52f2-beb0-4e8925f4dbc7
-- title:
--   Lemma 3.3 — Shapley value is bounded by the expected temporary bundle
-- statement:
--   For every concave instance and every fixed welfare-maximizing selection, $\phi_i\le v_i(\widehat x_i)$ for every agent.
--
--   Differences from the source: none.
-- source:
--   arXiv:2606.16743v1, Lemma 3.3, p. 9

import Definitions.hex_06.hex_4c.Def_ShapleyFair_ConcaveModel

noncomputable section

namespace ShapleyFair

/-- Lemma 3.3 for an arbitrary fixed welfare-maximizing selection. -/
theorem lemma_3_3 {n m : ℕ} (hn : 0 < n) (I : Instance n m)
    (hI : IsConcaveInstance I) (X : Finset (Fin n) → Allocation n m)
    (hX : IsWelfareSelection I X) :
    ∀ i, shapleyValue I i ≤ I.value i (expectedTemporary X i) := by sorry

end ShapleyFair
