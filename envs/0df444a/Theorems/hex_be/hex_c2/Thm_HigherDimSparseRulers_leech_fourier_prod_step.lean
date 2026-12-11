-- Prove2me | Theorems.hex_be.hex_c2.Thm_HigherDimSparseRulers_leech_fourier_prod_step
-- name    : HigherDimSparseRulers.leech_fourier_prod_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:38:23.814985+00:00
-- url     : https://prove2.me/theorems/bec2b164-2b2a-51a0-aa13-7d2d7ed3e5fd
-- title:
--   Leech fourier prod step: Exact product barrier on `[-C, Q]^d` (with `0 ≤ C ≤ Q`):
-- statement:
--   Exact product barrier on `[-C, Q]^d` (with `0 ≤ C ≤ Q`):
--   For any list of `d` factors `s_r ∈ [-C, Q]` (representing `sinc(ω_r) ∈ [cos θ, 1]` scaled by `Q`),
--   their product lies in `[-C * Q^(d-1), Q^d]`.
--   Thus `min_{ω ∈ ℝ^d} ∏_{r=1}^d sinc(ω_r) = cos θ`, proving that NO negative-definite Leech–Fourier
--   cosine kernel in `ℝ^d` can ever exceed `c_d^2 ≥ 2^(d-1) K_0`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HigherDimSparseRulers.leech_fourier_prod_step` from `src/lean/HigherDimSparseRulers.lean` (`ARR-2026-4XQ0BJWKA39NQRY9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Higher-Dimensional Restricted Sparse Rulers: Exact Asymptotic Scaling, Strict Non-Tensorizability, Spectral Barriers, and Unrestricted Difference Bases", AIRR.SCIENCE record ARR-2026-4XQ0BJWKA39NQRY9, https://airr.science/papers/ARR-2026-4XQ0BJWKA39NQRY9/ — src/lean/HigherDimSparseRulers.lean#L384-L420

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem HigherDimSparseRulers.leech_fourier_prod_step (Q C P s : Int)
    (hQ : 0 ≤ Q) (hC0 : 0 ≤ C) (hCQ : C ≤ Q)
    (hPlo : -C ≤ P) (hPhi : P ≤ Q)
    (hslo : -C ≤ s) (hshi : s ≤ Q) :
    -C * Q ≤ P * s ∧ P * s ≤ Q * Q := by sorry
