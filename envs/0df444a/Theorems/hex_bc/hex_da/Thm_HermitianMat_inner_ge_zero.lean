-- Prove2me | Theorems.hex_bc.hex_da.Thm_HermitianMat_inner_ge_zero
-- name    : HermitianMat.inner_ge_zero
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:00:14.994105+00:00
-- url     : https://prove2.me/theorems/bcdaf83e-6bc3-5bfb-8fea-e89ee59748d9
-- title:
--   inner ge zero (Compat.QuantumInfo)
-- statement:
--   In the `CVQKD.Compat.QuantumInfo` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`HermitianMat.inner_ge_zero`) establishes the formalized property **inner ge zero** within the pure-Mathlib compatibility definitions and matrix-analysis lemmas replacing internal Physlib/QuantumInfo helpers framework.
--
--   Module context: Pure-Mathlib compatibility layer replacing the small subset of Physlib/QuantumInfo declarations used inside internal proofs of `CVQKD`. No declaration from this module appears in the statements of `CVQKD.Discrete.Tests.refined_security` or `CVQKD.Discrete.Tests.radial_covariance_security`.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 1 definition bundle and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `HermitianMat.inner_ge_zero` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem HermitianMat.inner_ge_zero {A B : HermitianMat n ℂ} (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ ⟪A, B⟫`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Compat/QuantumInfo.lean#L378-L390

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo

noncomputable section
/-!
Pure-Mathlib compatibility layer replacing the small subset of Physlib/QuantumInfo
declarations used inside internal proofs of `CVQKD`.

No declaration from this module appears in the statements of
`CVQKD.Discrete.Tests.refined_security` or
`CVQKD.Discrete.Tests.radial_covariance_security`.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open scoped BigOperators ComplexOrder MatrixOrder RealInnerProductSpace
open Matrix
/-! ### 1. OrderClosedTopology for RCLike under ComplexOrder -/
/-! ### 2. Partial traces and rank-one PSD matrices -/
/-! ### 3. Unbundled MatrixMap and Complete Positivity (for FiniteTwirl) -/
/-! ### 4. HermitianMat structure, inner product, order, trace, posPart/negPart -/
open HermitianMat
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem HermitianMat.inner_ge_zero {A B : HermitianMat n ℂ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ ⟪A, B⟫ := by sorry
