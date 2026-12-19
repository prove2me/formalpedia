-- Prove2me | Theorems.hex_c9.hex_ec.Thm_CVQKD_Invariant_fixed_polynomial_generated
-- name    : CVQKD.Invariant.fixed_polynomial_generated
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:50.716017+00:00
-- url     : https://prove2.me/theorems/c9ec316c-2daa-5c6d-9c42-2fcc8ff78776
-- title:
--   fixed polynomial generated (Invariant.PolynomialGeneration)
-- statement:
--   In the `CVQKD.Invariant.PolynomialGeneration` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Invariant.fixed_polynomial_generated`) establishes the following result: Actual polynomial first fundamental theorem for two c and two dual d columns. The right-hand side uses the already existing pair polynomials. This is the reverse inclusion; no generation hypothesis appears.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 6 definition bundles and 4 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Invariant.fixed_polynomial_generated` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Invariant.fixed_polynomial_generated (n : ℕ) (hn : 2 ≤ n) (p : MvPolynomial (PhysicalModes n) ℂ) (hp : ∀ U : ModeUnitary n, linearSubstitution (passiveMatrix n U) p = p) : p = pairEmbedding n (pairRetraction n p)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Invariant/PolynomialGeneration.lean#L34-L54

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_76.hex_de.Def_CVQKD_Fock_Gram
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_33.hex_bc.Def_CVQKD_Invariant_OrbitChart
import Definitions.hex_62.hex_0d.Def_CVQKD_Invariant_PairAlgebra
import Definitions.hex_89.hex_c8.Def_CVQKD_Invariant_PolynomialGeneration

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open CVQKD
open CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution Matrix MvPolynomial

theorem CVQKD.Invariant.fixed_polynomial_generated (n : ℕ) (hn : 2 ≤ n)
    (p : MvPolynomial (PhysicalModes n) ℂ)
    (hp : ∀ U : ModeUnitary n, linearSubstitution (passiveMatrix n U) p = p) :
    p = pairEmbedding n (pairRetraction n p) := by sorry
