-- Prove2me | Theorems.hex_aa.hex_54.Thm_CVQKD_Purification_secondQuantization_conjugate_ket
-- name    : CVQKD.Purification.secondQuantization_conjugate_ket
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:20:37.782096+00:00
-- url     : https://prove2.me/theorems/aa541deb-c6ec-5b59-8185-e73db51dfd6b
-- title:
--   second Quantization conjugate ket (Purification.ConjugateAction)
-- statement:
--   In the `CVQKD.Purification.ConjugateAction` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Purification.secondQuantization_conjugate_ket`) establishes the following result: The canonical conjugate copy uses entrywise conjugation, not the adjoint representation. Occupation weights are real, so the same convention lifts.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 3 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Purification.secondQuantization_conjugate_ket` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Purification.secondQuantization_conjugate_ket (U : Matrix.unitaryGroup M ℂ) (a b : Occupation M) : secondQuantization (Matrix.UnitaryGroup.map_star U) (occupationKet b) a = conj (secondQuantization U (occupationKet b) a)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/ConjugateAction.lean#L29-L43

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_d2.hex_56.Def_CVQKD_Purification_CutoffAction

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
open CVQKD
open CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant MvPolynomial Matrix
variable {M : Type*} [Fintype M] [DecidableEq M]

theorem CVQKD.Purification.secondQuantization_conjugate_ket (U : Matrix.unitaryGroup M ℂ)
    (a b : Occupation M) :
    secondQuantization (Matrix.UnitaryGroup.map_star U) (occupationKet b) a =
      conj (secondQuantization U (occupationKet b) a) := by sorry
