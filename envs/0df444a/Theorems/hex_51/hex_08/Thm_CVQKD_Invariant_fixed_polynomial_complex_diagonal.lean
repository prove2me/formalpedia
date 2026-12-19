-- Prove2me | Theorems.hex_51.hex_08.Thm_CVQKD_Invariant_fixed_polynomial_complex_diagonal
-- name    : CVQKD.Invariant.fixed_polynomial_complex_diagonal
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:41.264982+00:00
-- url     : https://prove2.me/theorems/510877de-c6b1-5a57-91a1-84953169e695
-- title:
--   fixed polynomial complex diagonal (Invariant.DiagonalWeights)
-- statement:
--   In the `CVQKD.Invariant.DiagonalWeights` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Invariant.fixed_polynomial_complex_diagonal`) establishes the following result: Extension from unit phases to every invertible complex diagonal, proved by the actual occupation weights rather than assumed complexification.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 6 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Invariant.fixed_polynomial_complex_diagonal` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Invariant.fixed_polynomial_complex_diagonal (n : ℕ) (p : MvPolynomial (PhysicalModes n) ℂ) (hp : ∀ U : ModeUnitary n, linearSubstitution (passiveMatrix n U) p = p) (z : Fin n → ℂ) (hz : ∀ r, z r ≠ 0) : variableScaling (Sum.elim (fun ri => z ri.1) (fun rj => (z rj.1)⁻¹)) p = p`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Invariant/DiagonalWeights.lean#L112-L132

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_76.hex_de.Def_CVQKD_Fock_Gram
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_0e.hex_04.Def_CVQKD_Invariant_DiagonalWeights
import Definitions.hex_63.hex_ab.Def_CVQKD_Invariant_PhotonSectors
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
open CVQKD
open CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial
variable {M : Type*} [Fintype M] [DecidableEq M]

theorem CVQKD.Invariant.fixed_polynomial_complex_diagonal (n : ℕ) (p : MvPolynomial (PhysicalModes n) ℂ)
    (hp : ∀ U : ModeUnitary n, linearSubstitution (passiveMatrix n U) p = p)
    (z : Fin n → ℂ) (hz : ∀ r, z r ≠ 0) :
    variableScaling (Sum.elim (fun ri => z ri.1) (fun rj => (z rj.1)⁻¹)) p = p := by sorry
