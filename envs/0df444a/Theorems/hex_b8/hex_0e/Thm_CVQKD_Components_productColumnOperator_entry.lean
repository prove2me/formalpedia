-- Prove2me | Theorems.hex_b8.hex_0e.Thm_CVQKD_Components_productColumnOperator_entry
-- name    : CVQKD.Components.productColumnOperator_entry
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:32:23.999559+00:00
-- url     : https://prove2.me/theorems/b80e5d6c-046b-5e62-90a4-476545201616
-- title:
--   product Column Operator entry (Components.FiniteColumnProducts)
-- statement:
--   In the `CVQKD.Components.FiniteColumnProducts` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.productColumnOperator_entry`) establishes the formalized property **product Column Operator entry** within the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces framework.
--
--   Module context: Finite products of actual one-copy column series. Positive count integrals provide genuine trace-norm convergence without trace-class completeness.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 9 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.productColumnOperator_entry` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.productColumnOperator_entry (n : ℕ) (v : Fin n → J → CanonicalCopy 1) (T : Fin n → HermitianTC (CanonicalCopy 1)) (hn : ∀ i, HasSum (fun k => ‖v i k‖ ^ 2) 1) (hs : ∀ i, HasSum (fun k => rankOneHermitian (v i k)) (T i)) (a b : Occupation (ABModes n)) : operator (productColumnOperator n v) (occupationKet b) a = ∏ i, operator (T i) (occupationKet (copyOccupationCopies n b i)) (copyOccupationC...`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/FiniteColumnProducts.lean#L86-L100

import Definitions.hex_ae.hex_33.Def_CVQKD_Components_FiniteColumnProducts
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions

noncomputable section
/-! Finite products of actual one-copy column series. Positive count integrals
provide genuine trace-norm convergence without trace-class completeness. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical
open MeasureTheory
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {J : Type*} [Countable J]
open scoped CVQKD.Components.LocalInst_CVQKD_Components_FiniteColumnProducts

theorem CVQKD.Components.productColumnOperator_entry (n : ℕ) (v : Fin n → J → CanonicalCopy 1)
    (T : Fin n → HermitianTC (CanonicalCopy 1))
    (hn : ∀ i, HasSum (fun k => ‖v i k‖ ^ 2) 1)
    (hs : ∀ i, HasSum (fun k => rankOneHermitian (v i k)) (T i))
    (a b : Occupation (ABModes n)) :
    operator (productColumnOperator n v) (occupationKet b) a =
      ∏ i, operator (T i) (occupationKet (copyOccupationCopies n b i)) (copyOccupationCopies n a i) := by sorry
