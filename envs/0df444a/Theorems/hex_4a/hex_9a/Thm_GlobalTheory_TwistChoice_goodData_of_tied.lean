-- Prove2me | Theorems.hex_4a.hex_9a.Thm_GlobalTheory_TwistChoice_goodData_of_tied
-- name    : GlobalTheory.TwistChoice.goodData_of_tied
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:19:40.221717+00:00
-- url     : https://prove2.me/theorems/4a9a3b09-ec61-52d1-b896-f9d587ce4a01
-- title:
--   Twist Choice: good Data of tied
-- statement:
--   The Twist Choice construction uses the good Data of tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L458-L462
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L458-L462

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : D7}

theorem GlobalTheory.TwistChoice.goodData_of_tied {C : NChoice D} {I : TwIn D} (ht : NChTie D C) (h : TwConjAt D C) (h' : TwGoodAt D C I) :
    GoodData I (fun w => NChoicePack C w.1) C.sd ∧ Records C (fun w => NChoicePack C w.1) C.sd ∧ ReadElsewhere D ∧
      ∀ w : TwPl D, RankTie (NChoicePack C w.1) (C.sd w.1) w.1 := by sorry
