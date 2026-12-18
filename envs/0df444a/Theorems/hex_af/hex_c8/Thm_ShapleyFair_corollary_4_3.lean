-- Prove2me | Theorems.hex_af.hex_c8.Thm_ShapleyFair_corollary_4_3
-- name    : ShapleyFair.corollary_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:40.745754+00:00
-- url     : https://prove2.me/theorems/afc82cdb-c8c6-5ac1-bf0c-27f101b1b0e4
-- title:
--   Corollary 4.3 — recursive single-item Shapley formula
-- statement:
--   In the same sorted setting, $\phi_i=(v_i-v_{i+1})/i+\phi_{i+1}$, using zero for the dummy $(n+1)$st agent.
--
--   Differences from the source:
--   - encoding: ranks are numbered $1,\ldots,n$ → ranks are `Fin n`, denominators are shifted by one, and an out-of-range successor has value and Shapley value zero; reason: this is the identical recursion under zero-based indices.
-- source:
--   arXiv:2606.16743v1, Corollary 4.3, p. 16

import Definitions.hex_9d.hex_39.Def_ShapleyFair_LinearModel

noncomputable section

namespace ShapleyFair

/-- Corollary 4.3, including the dummy `(n+1)`st Shapley value zero. -/
theorem corollary_4_3 {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (hsorted : Antitone a) :
    ∀ i, itemShapley a i =
      (a i - nextValue a i) / (i.1 + 1 : ℝ) +
        if h : i.1 + 1 < n then itemShapley a ⟨i.1 + 1, h⟩ else 0 := by sorry

end ShapleyFair
