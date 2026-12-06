-- Prove2me | Theorems.hex_b6.hex_8a.Thm_GlobalTheory_TwistChoice_firstPass_spec
-- name    : GlobalTheory.TwistChoice.firstPass_spec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:49:19.163817+00:00
-- url     : https://prove2.me/theorems/b68a799f-d6ee-53ce-a30e-74b8eb19796d
-- title:
--   Twist Choice: first Pass spec
-- statement:
--   The Twist Choice construction uses the first Pass spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L545-L571
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L545-L571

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

theorem GlobalTheory.TwistChoice.firstPass_spec {E : IntegralHeckeForms.XD D} {N0 : D.ntw.Tw → ℕ} (h : FirstInputs D E N0) (A : Finset ℕ) :
    FirstPass D E N0 A (firstPass D E N0 A) := by sorry
