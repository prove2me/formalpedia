-- Prove2me | Theorems.hex_4f.hex_4f.Thm_P2M_GlobalTheory_TwistChoice_exists_heq__f789af7baf9d
-- name    : P2M_GlobalTheory_TwistChoice_exists_heq__f789af7baf9d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:44:40.438148+00:00
-- url     : https://prove2.me/theorems/4f4fc523-5269-577f-9355-2026fc370154
-- title:
--   P2 M Global Theory Twist Choice exists heq  f789af7baf9d: P2 M Global Theory Twist Choice exists heq  f789af7baf9d
-- statement:
--   The P2 M Global Theory Twist Choice exists heq  f789af7baf9d construction uses the P2 M Global Theory Twist Choice exists heq  f789af7baf9d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L580-L580
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L580-L580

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

theorem P2M_GlobalTheory_TwistChoice_exists_heq__f789af7baf9d {α β : Type} (h : α = β) (b : β) : ∃ a : α, HEq a b := by sorry

alias «GlobalTheory».«TwistChoice».«exists_heq'» := P2M_GlobalTheory_TwistChoice_exists_heq__f789af7baf9d
