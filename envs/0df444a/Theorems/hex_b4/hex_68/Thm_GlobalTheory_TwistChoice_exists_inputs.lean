-- Prove2me | Theorems.hex_b4.hex_68.Thm_GlobalTheory_TwistChoice_exists_inputs
-- name    : GlobalTheory.TwistChoice.exists_inputs
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:45:15.199177+00:00
-- url     : https://prove2.me/theorems/b46807da-e5df-5ea6-840b-de251f3b303f
-- title:
--   Twist Choice: exists inputs
-- statement:
--   The Twist Choice construction uses the exists inputs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L20-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L20-L29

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

theorem GlobalTheory.TwistChoice.exists_inputs (E : IntegralHeckeForms.XD D) (N0 : D.ntw.Tw → ℕ) (hR : FullRank D E) (hT : IntegralHeckeForms.adm7 D E) :
    ∃ S, ∀ i, D.ntw.NonzeroIndexPlace i → TwIn.Ok ⟨E, N0, S⟩ i := by sorry
