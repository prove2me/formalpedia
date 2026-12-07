-- Prove2me | Theorems.hex_97.hex_6c.Thm_GlobalTheory_LiftExpSplit_mem_window
-- name    : GlobalTheory.LiftExpSplit.mem_window
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:41:02.63265+00:00
-- url     : https://prove2.me/theorems/976c19a5-c661-55a5-821a-f927b57d1ab8
-- title:
--   Lift Exp Split: mem window
-- statement:
--   The Lift Exp Split construction uses the mem window property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LiftColumnRowSetup.lean#L84-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LiftColumnRowSetup.lean#L84-L91

import Mathlib
import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_e5.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_41.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LocalErrorBoundPlaces
import Definitions.hex_19.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrystallineLatticeOfJumpPoints
import Definitions.hex_6e.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfCrystallineLift
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_d7.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseFont
import Definitions.hex_74.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CoefficientCompatibilityOf
import Definitions.hex_c8.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StatementJAll
import Definitions.hex_38.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontainePropertiesAllPlacesStatement
import Definitions.hex_29.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnrCrysAtRangePrime
import Definitions.hex_31.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmG2TwistSetupStatement
import Definitions.hex_3e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConstantsFromAdmittedLocalGaloisStatementsStatement
import Definitions.hex_29.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftColumnRowSetup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
noncomputable section
open GlobalTheory GlobalTheory.LiftExpSplit
open Module
variable {D : D7}

theorem GlobalTheory.LiftExpSplit.mem_window (L : SizeData₂ D) (a : ℤ) (ha : |(a : ℝ)| ≤ Formalism.MainNotions.TwistedPlaces.hB L) :
    a ∈ Set.Icc (-(Formalism.MainNotions.N.hN L : ℤ)) (Formalism.MainNotions.N.hN L) := by sorry
