-- Prove2me | Theorems.hex_d7.hex_0b.Thm_CVQKD_FockKernelSeries_tsum_kernelCoeff_eq
-- name    : CVQKD.FockKernelSeries.tsum_kernelCoeff_eq
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:00.811365+00:00
-- url     : https://prove2.me/theorems/d70b63e0-28ed-57d4-9667-c2773eb66a56
-- title:
--   tsum kernel Coeff eq (Fock.KernelEvaluation)
-- statement:
--   In the `CVQKD.Fock.KernelEvaluation` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.FockKernelSeries.tsum_kernelCoeff_eq`) establishes the following result: Summability is enough to determine the sum of the actual kernel series.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 2 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.FockKernelSeries.tsum_kernelCoeff_eq` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.FockKernelSeries.tsum_kernelCoeff_eq {n : ℕ} {T D : ℂ} (h : Summable (kernelCoeff n T D)) : (∑' k, kernelCoeff n T D k) = (1 - T + D)⁻¹ ^ n`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Fock/KernelEvaluation.lean#L54-L58

import Definitions.hex_e8.hex_5c.Def_CVQKD_Fock_KernelEvaluation
import Definitions.hex_43.hex_a5.Def_CVQKD_Fock_KernelSeries

/-! Evaluation of the actual scalar kernel coefficients.
The mixed evaluation theorem exposes its summability hypothesis; the
two-root theorem proves summability under strict scalar norm bounds.
No physical Fock overlap or invariant-space identification is assumed. -/
open CVQKD
open CVQKD.FockKernelSeries
open PowerSeries

theorem CVQKD.FockKernelSeries.tsum_kernelCoeff_eq {n : ℕ} {T D : ℂ}
    (h : Summable (kernelCoeff n T D)) :
    (∑' k, kernelCoeff n T D k) = (1 - T + D)⁻¹ ^ n := by sorry
