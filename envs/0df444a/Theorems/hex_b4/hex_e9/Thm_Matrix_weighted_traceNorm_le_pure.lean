-- Prove2me | Theorems.hex_b4.hex_e9.Thm_Matrix_weighted_traceNorm_le_pure
-- name    : Matrix.weighted_traceNorm_le_pure
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:33.058617+00:00
-- url     : https://prove2.me/theorems/b4e97957-9a3b-5f6c-8c0c-218a98a1013a
-- title:
--   weighted trace Norm le pure (Compat.QuantumInfo)
-- statement:
--   In the `CVQKD.Compat.QuantumInfo` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`Matrix.weighted_traceNorm_le_pure`) establishes the following result: Weighted trace norm bound `‖R X R‖₁ ≤ √(Tr R⁴) * ‖X‖_HS` for `R ≥ 0` and Hermitian `X`, proved via polar decomposition and two elementary Hilbert-Schmidt Cauchy-Schwarz steps.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 1 definition bundle and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `Matrix.weighted_traceNorm_le_pure` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem Matrix.weighted_traceNorm_le_pure (R : Matrix n n ℂ) (hR : R.PosSemidef) (X : HermitianMat n ℂ) : (R * X.mat * R).traceNorm ≤ Real.sqrt (R ^ 4).trace.re * ‖X‖`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Compat/QuantumInfo.lean#L922-L989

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
/-! ### 5. Matrix trace norm and polar-decomposition / Cauchy-Schwarz inequalities -/
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem Matrix.weighted_traceNorm_le_pure (R : Matrix n n ℂ) (hR : R.PosSemidef)
    (X : HermitianMat n ℂ) :
    (R * X.mat * R).traceNorm ≤ Real.sqrt (R ^ 4).trace.re * ‖X‖ := by sorry
