-- Prove2me | Theorems.hex_9a.hex_c0.Thm_CVQKD_Purification_vec_covariance
-- name    : CVQKD.Purification.vec_covariance
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:00.655199+00:00
-- url     : https://prove2.me/theorems/9ac0491e-68bd-5cac-8991-2b7695c38d8d
-- title:
--   vec covariance (Purification.Vectorization)
-- statement:
--   In the `CVQKD.Purification.Vectorization` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Purification.vec_covariance`) establishes the following result: The conjugations follow from the literal coefficients and hold for every matrix W, without any invertibility assumption.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 2 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Purification.vec_covariance` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Purification.vec_covariance (W C : Matrix I I ℂ) : (W ⊗ₖ W.map (starRingEnd ℂ)) *ᵥ (CVQKD.Purification.vec C : I × I → ℂ) = (CVQKD.Purification.vec (W * C * Wᴴ) : I × I → ℂ)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/Vectorization.lean#L55-L71

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_89.hex_a1.Def_CVQKD_Purification_Vectorization

noncomputable section
/-! Literal occupation-basis vectorization. These finite algebraic identities
do not identify a mixed invariant state with an invariant vector. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
open CVQKD
open CVQKD.Purification
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]
omit [DecidableEq I]

theorem CVQKD.Purification.vec_covariance (W C : Matrix I I ℂ) :
    (W ⊗ₖ W.map (starRingEnd ℂ)) *ᵥ (CVQKD.Purification.vec C : I × I → ℂ) =
      (CVQKD.Purification.vec (W * C * Wᴴ) : I × I → ℂ) := by sorry
