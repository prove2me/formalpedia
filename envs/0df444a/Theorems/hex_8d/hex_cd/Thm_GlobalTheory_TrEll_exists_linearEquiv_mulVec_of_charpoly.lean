-- Prove2me | Theorems.hex_8d.hex_cd.Thm_GlobalTheory_TrEll_exists_linearEquiv_mulVec_of_charpoly
-- name    : GlobalTheory.TrEll.exists_linearEquiv_mulVec_of_charpoly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:45:33.872188+00:00
-- url     : https://prove2.me/theorems/8dcdf5e9-c8a9-5ad2-8f67-2f665f1097ee
-- title:
--   Tr Ell: exists linear Equiv mul Vec of charpoly
-- statement:
--   The Tr Ell construction uses the exists linear Equiv mul Vec of charpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsAdjoinRootLinearEquivOfCharpolyEq.lean#L13-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsAdjoinRootLinearEquivOfCharpolyEq.lean#L13-L48

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_78.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAdjoinRootLinearEquivOfCharpolyEq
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
noncomputable section
open GlobalTheory GlobalTheory.TrEll

theorem GlobalTheory.TrEll.exists_linearEquiv_mulVec_of_charpoly (F E : Type) [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (P : PPol σ n) (A : Matrix (Fin n) (Fin n) E) (hA : A.charpoly = P.1) :
    ∃ φ : Fld P ≃ₗ[E] (Fin n → E), ∀ y, A *ᵥ φ y = φ (alpha P * y) := by sorry
