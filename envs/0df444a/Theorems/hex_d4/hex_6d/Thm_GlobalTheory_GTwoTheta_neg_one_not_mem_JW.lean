-- Prove2me | Theorems.hex_d4.hex_6d.Thm_GlobalTheory_GTwoTheta_neg_one_not_mem_JW
-- name    : GlobalTheory.GTwoTheta.neg_one_not_mem_JW
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:19:50.617971+00:00
-- url     : https://prove2.me/theorems/d46d288b-ea8e-5692-9c85-71e4aaa1a63d
-- title:
--   GTwo Theta: neg one not mem JW
-- statement:
--   The GTwo Theta construction uses the neg one not mem JW property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmG2OfDecomposition.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmG2OfDecomposition.lean#L47-L49

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_27.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoefficientExtensionDecomposition
import Definitions.hex_d1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpIffMultNeZero
import Definitions.hex_0d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineSummandAndDualFromInverseCharacterTwi
import Definitions.hex_fb.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AmbientJumpBlockOfAdmissibleDecompositionStatement
import Definitions.hex_74.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H0VanishOfZeroMultiplicityStatement
import Definitions.hex_43.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsCrystallineSpan
import Definitions.hex_cb.hex_61.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JumpSetDistinctOfRealPlaceFacts
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmDecompIffDecomp
import Definitions.hex_f4.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmG2OfDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
noncomputable section
open GlobalTheory GlobalTheory.GTwoTheta
open Formalism.MainNotions.AdmissibleParameterJ
variable {D : D7}

theorem GlobalTheory.GTwoTheta.neg_one_not_mem_JW {L : SizeData₂ D} (hc : jcCondition L) (j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ D.R.m)
    (ρ : D.what₂.Tau) (up : Bool) : (-1 : ℚ) ∉ JW D up j ρ := by sorry
