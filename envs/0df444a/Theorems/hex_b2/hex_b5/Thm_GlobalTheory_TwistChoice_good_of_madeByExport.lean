-- Prove2me | Theorems.hex_b2.hex_b5.Thm_GlobalTheory_TwistChoice_good_of_madeByExport
-- name    : GlobalTheory.TwistChoice.good_of_madeByExport
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:46:06.497487+00:00
-- url     : https://prove2.me/theorems/b2b58cda-5bb4-54a1-a908-db205f2a326f
-- title:
--   Twist Choice: good of made By Export
-- statement:
--   The Twist Choice construction uses the good of made By Export property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L444-L452
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L444-L452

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

theorem GlobalTheory.TwistChoice.good_of_madeByExport {C : NChoice D} {E : IntegralHeckeForms.XD D} {N0 : D.ntw.Tw → ℕ} (hconds : IntegralHeckeForms.aux₃ D (BlochKatoReduction.bk0 D) E N0)
    (hS : TwistedPairSettingHyps D) (hR : FullRank D E) (hT : IntegralHeckeForms.adm7 D E) (hG : IsGalois ℚ ↥D.LL0) (ht : NChTie D C)
    (h : MadeByExport C E N0) : TwConjAt D C ∧ ∃ S, TwGoodAt D C ⟨E, N0, S⟩ := by sorry
