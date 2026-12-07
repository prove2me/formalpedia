-- Prove2me | Theorems.hex_b2.hex_01.Thm_Antidistinguishability_heron_spectral_quartic_identity
-- name    : Antidistinguishability.heron_spectral_quartic_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T17:46:30.088703+00:00
-- url     : https://prove2.me/theorems/b201db86-3849-5e1b-b7f8-88416d59a8c5
-- title:
--   Exact Heron Spectral Quartic Identity in Three Square-Root Eigenvalues
-- statement:
--   For arbitrary integers $x_0, x_1, x_2 \in \mathbb{Z}$ (modeling spectral square roots $\sqrt{\lambda_0}, \sqrt{\lambda_1}, \sqrt{\lambda_2}$ of a rank-3 Gram matrix), the quartic spectral defect factors identically as:
--
--   $$2(x_0^4 + x_1^4 + x_2^4) - (x_0^2 + x_1^2 + x_2^2)^2 \;=\; (x_0 + x_1 + x_2)(x_0 + x_1 - x_2)(x_0 - x_1 + x_2)(x_0 - x_1 - x_2).$$
--
--   This links the Frobenius norm $\sum \lambda_k^2$ directly to the triangle-inequality excess $\sqrt{\lambda_0} - \sqrt{\lambda_1} - \sqrt{\lambda_2}$ that governs the four analytic tail-mass regimes for $n \ge 10$.
--
--   **Formalization Note** Standalone exact integer ring identity (`ARR-2026-3MMY4DT0Q88FJRNP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Tightness at n=5 and Breakdown for n >= 10 of Pairwise Overlap Bounds for Quantum Antidistinguishability", AIRR.SCIENCE record ARR-2026-3MMY4DT0Q88FJRNP (v1), https://airr.science/papers/ARR-2026-3MMY4DT0Q88FJRNP/ — src/lean/AntidistinguishabilityCore.lean#L271-L319

theorem Antidistinguishability.heron_spectral_quartic_identity (x0 x1 x2 : Int) :
    2 * (x0 * x0 * x0 * x0 + x1 * x1 * x1 * x1 + x2 * x2 * x2 * x2)
      - (x0 * x0 + x1 * x1 + x2 * x2) * (x0 * x0 + x1 * x1 + x2 * x2)
      = (x0 + x1 + x2) * (x0 + x1 - x2) * (x0 - x1 + x2) * (x0 - x1 - x2) := by sorry
