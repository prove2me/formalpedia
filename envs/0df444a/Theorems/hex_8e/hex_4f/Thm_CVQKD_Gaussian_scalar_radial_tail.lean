-- Prove2me | Theorems.hex_8e.hex_4f.Thm_CVQKD_Gaussian_scalar_radial_tail
-- name    : CVQKD.Gaussian.scalar_radial_tail
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:24.001681+00:00
-- url     : https://prove2.me/theorems/8e4f6fc4-93a0-53f5-9750-662d9994b660
-- title:
--   scalar radial tail (Gaussian.RadialTail)
-- statement:
--   In the `CVQKD.Gaussian.RadialTail` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Gaussian.scalar_radial_tail`) establishes the following result: The exact manuscript scalar radial tail, for all requested parameters, with the actual normalized beta integral and original B_{n,K}.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 4, importing 3 definition bundles and 6 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Gaussian.scalar_radial_tail` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Gaussian.scalar_radial_tail {n k K : ℕ} (hn : 4 ≤ n) (hk : k ≤ K) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) : radialOmittedIntegral n k η ≤ Bnk n K * (1 - regularizedBeta n K η)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Gaussian/RadialTail.lean#L325-L331

import Definitions.hex_5c.hex_38.Def_CVQKD_Gaussian_BetaBinomial
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_4b.hex_5f.Def_CVQKD_Gaussian_SectorEnvelope

noncomputable section
/-! # The p=q=2 scalar radial-tail theorem

The integrand is the literal degree probability times the radial density in
Section 3 of the manuscript. Integrability, singular endpoint cancellation,
finite-sum integration, the union bound and exact beta normalization are proved.
The result includes the literal half-open omitted domain and the exact original
prefactor. No coherent-state resolution or operator theorem is assumed here.
-/
open MeasureTheory Set Filter
open scoped BigOperators
open CVQKD
open CVQKD.Gaussian

theorem CVQKD.Gaussian.scalar_radial_tail {n k K : ℕ} (hn : 4 ≤ n) (hk : k ≤ K)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    radialOmittedIntegral n k η ≤ Bnk n K * (1 - regularizedBeta n K η) := by sorry
