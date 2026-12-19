-- Prove2me | Theorems.hex_cc.hex_8f.Thm_CVQKD_Invariant_fixed_polynomial_GL
-- name    : CVQKD.Invariant.fixed_polynomial_GL
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:20:33.159729+00:00
-- url     : https://prove2.me/theorems/cc8f5c4b-af2d-59a8-bde8-b3e47859b239
-- title:
--   fixed polynomial GL (Invariant.Complexification)
-- statement:
--   In the `CVQKD.Invariant.Complexification` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Invariant.fixed_polynomial_GL`) establishes the following result: The polynomial U(n) invariance extends to GL(n,C) with the inverse dual bank. Diagonal balance and the proved unitary-diagonal factorization discharge all complexification premises. No Lie algebra or connectedness assumption.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 6 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Invariant.fixed_polynomial_GL` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Invariant.fixed_polynomial_GL (n : ℕ) (p : MvPolynomial (PhysicalModes n) ℂ) (hp : ∀ U : ModeUnitary n, linearSubstitution (passiveMatrix n U) p = p) (g : GeneralLinearModes n) : glSubstitution n g p = p`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Invariant/Complexification.lean#L52-L67

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_76.hex_de.Def_CVQKD_Fock_Gram
import Definitions.hex_c8.hex_e1.Def_CVQKD_Invariant_Complexification
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_0e.hex_04.Def_CVQKD_Invariant_DiagonalWeights
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped BigOperators ComplexConjugate Classical
open CVQKD
open CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial Matrix

theorem CVQKD.Invariant.fixed_polynomial_GL (n : ℕ) (p : MvPolynomial (PhysicalModes n) ℂ)
    (hp : ∀ U : ModeUnitary n, linearSubstitution (passiveMatrix n U) p = p)
    (g : GeneralLinearModes n) : glSubstitution n g p = p := by sorry
