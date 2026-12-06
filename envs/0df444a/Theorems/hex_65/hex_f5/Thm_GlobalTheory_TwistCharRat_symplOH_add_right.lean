-- Prove2me | Theorems.hex_65.hex_f5.Thm_GlobalTheory_TwistCharRat_symplOH_add_right
-- name    : GlobalTheory.TwistCharRat.symplOH_add_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T23:09:43.442148+00:00
-- url     : https://prove2.me/theorems/65f53577-8900-50ee-8653-1882a0600b92
-- title:
--   Twist Char Rat: sympl OH add right
-- statement:
--   The Twist Char Rat construction uses the sympl OH add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WittTowerRestrictionWeilCharacterRationalEqOne.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WittTowerRestrictionWeilCharacterRationalEqOne.lean#L20-L23

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertieStatement
import Definitions.hex_5e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisOApplyZero
import Definitions.hex_6f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedHeisenbergTermsPermutedRationalUnitary
import Definitions.hex_f1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittTowerRestrictionWeilCharacterRationalEqOne
import Theorems.hex_f4.hex_4b.Thm_GlobalTheory_FinTranslate_symplOH_add_right
import Theorems.hex_31.hex_8f.Thm_GlobalTheory_OrientedHeis_symplOH_add_right
import Theorems.hex_90.hex_cc.Thm_GlobalTheory_SplitScalar_symplOH_add_right
import Theorems.hex_1c.hex_32.Thm_GlobalTheory_WeilVacMove_symplOH_add_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwistCharRat
local infixl:70 " ⬝ " => HMul.hMul
variable {D : D7}

theorem GlobalTheory.TwistCharRat.symplOH_add_right {S T : HSp D} (x y y' : WO S T) :
    symplOH S T x (y + y') = symplOH S T x y + symplOH S T x y' := by sorry
