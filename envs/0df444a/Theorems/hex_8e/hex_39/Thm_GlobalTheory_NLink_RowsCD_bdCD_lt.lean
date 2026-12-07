-- Prove2me | Theorems.hex_8e.hex_39.Thm_GlobalTheory_NLink_RowsCD_bdCD_lt
-- name    : GlobalTheory.NLink.RowsCD.bdCD_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:39:59.599293+00:00
-- url     : https://prove2.me/theorems/8e392171-dca2-5d91-8d71-0907cb924175
-- title:
--   Rows CD: bd CD lt
-- statement:
--   The Rows CD construction uses the bd CD lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RowsCDRowConditionLocalBounds.lean#L52-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RowsCDRowConditionLocalBounds.lean#L52-L58

import Mathlib
import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_e5.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_6e.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfCrystallineLift
import Definitions.hex_fe.hex_b7.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_TwentyWordsLeB
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_bf.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RowBoundsOfAllLettersThickStatement
import Definitions.hex_b3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RowBoundAtPlaceOfLatticeColengthBoundStatement
import Definitions.hex_2a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RowBoundsOfNonThickLetterStatement
import Definitions.hex_93.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RowsCDRowConditionLocalBounds
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
open GlobalTheory GlobalTheory.NLink GlobalTheory.NLink.RowsCD

theorem GlobalTheory.NLink.RowsCD.bdCD_lt {D : D7} (L : SizeData₂ D) (bd : Prop) (l : ℕ) (lam : HeightOneSpectrum (𝓞 D.host.E))
    (K₁ K₂ K₃ : ℝ) : Formalism.MainNotions.N.bdCD L bd l lam K₁ K₂ K₃ < Formalism.MainNotions.N.bdCD L bd l lam K₁ (K₂ + 1) K₃ := by sorry
