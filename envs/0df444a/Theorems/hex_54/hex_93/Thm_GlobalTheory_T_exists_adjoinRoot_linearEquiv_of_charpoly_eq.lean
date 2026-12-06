-- Prove2me | Theorems.hex_54.hex_93.Thm_GlobalTheory_T_exists_adjoinRoot_linearEquiv_of_charpoly_eq
-- name    : GlobalTheory.T.exists_adjoinRoot_linearEquiv_of_charpoly_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:25:50.006875+00:00
-- url     : https://prove2.me/theorems/54938420-8072-56d3-baf4-95208d2052a5
-- title:
--   T: exists adjoin Root linear Equiv of charpoly eq
-- statement:
--   The T construction uses the exists adjoin Root linear Equiv of charpoly eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsAdjoinRootLinearEquivOfCharpolyEqStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsAdjoinRootLinearEquivOfCharpolyEqStatement.lean#L12-L13

import Mathlib
import Definitions.hex_78.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAdjoinRootLinearEquivOfCharpolyEq
import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_d3.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAdjoinRootLinearEquivOfCharpolyEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_adjoinRoot_linearEquiv_of_charpoly_eq : ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (P : PPol σ n) (A : Matrix (Fin n) (Fin n) E), A.charpoly = P.1 → ∃ φ : Fld P ≃ₗ[E] (Fin n → E), ∀ y, A *ᵥ φ y = φ (alpha P * y) := by sorry
