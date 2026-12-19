-- Prove2me | Theorems.hex_5b.hex_21.Thm_MatrixMap_IsCompletelyPositive_IsPositive
-- name    : MatrixMap.IsCompletelyPositive.IsPositive
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:05.111199+00:00
-- url     : https://prove2.me/theorems/5b218269-6377-50fb-8fa2-cfbb6883cae4
-- title:
--   Is Positive (Compat.QuantumInfo)
-- statement:
--   In the `CVQKD.Compat.QuantumInfo` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`MatrixMap.IsCompletelyPositive.IsPositive`) establishes the formalized property **Is Positive** within the pure-Mathlib compatibility definitions and matrix-analysis lemmas replacing internal Physlib/QuantumInfo helpers framework.
--
--   Module context: Pure-Mathlib compatibility layer replacing the small subset of Physlib/QuantumInfo declarations used inside internal proofs of `CVQKD`. No declaration from this module appears in the statements of `CVQKD.Discrete.Tests.refined_security` or `CVQKD.Discrete.Tests.radial_covariance_security`.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 1 definition bundle and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `MatrixMap.IsCompletelyPositive.IsPositive` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem MatrixMap.IsCompletelyPositive.IsPositive {Φ : MatrixMap I J ℂ} (hΦ : IsCompletelyPositive Φ) {M : Matrix I I ℂ} (hM : M.PosSemidef) : (Φ M).PosSemidef`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Compat/QuantumInfo.lean#L104-L130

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
open MatrixMap
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem MatrixMap.IsCompletelyPositive.IsPositive {Φ : MatrixMap I J ℂ}
    (hΦ : IsCompletelyPositive Φ) {M : Matrix I I ℂ} (hM : M.PosSemidef) :
    (Φ M).PosSemidef := by sorry
