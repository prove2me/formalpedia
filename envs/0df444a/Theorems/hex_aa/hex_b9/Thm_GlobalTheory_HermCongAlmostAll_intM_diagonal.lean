-- Prove2me | Theorems.hex_aa.hex_b9.Thm_GlobalTheory_HermCongAlmostAll_intM_diagonal
-- name    : GlobalTheory.HermCongAlmostAll.intM_diagonal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:28:39.234833+00:00
-- url     : https://prove2.me/theorems/aab97faa-b734-5230-ae41-987159d8d89b
-- title:
--   Herm Cong Almost All: int M diagonal
-- statement:
--   The Herm Cong Almost All construction uses the int M diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EventuallyHermitianIntegrallyCongruentCmExt.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EventuallyHermitianIntegrallyCongruentCmExt.lean#L67-L71

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_06.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCyclicOfFiniteQuotient
import Definitions.hex_8c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsOrthogonalBasisDotProductApplyEq
import Definitions.hex_31.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyHermitianIntegrallyCongruentCmExt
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
open GlobalTheory GlobalTheory.HermCongAlmostAll
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.HermCongAlmostAll.intM_diagonal {v : HeightOneSpectrum (𝓞 F)} {c : Fin n → Fv F v ⊗[F] E}
    (hc : ∀ i, c i ∈ intLoc F E v) : IntM v (Matrix.diagonal c) := by sorry
