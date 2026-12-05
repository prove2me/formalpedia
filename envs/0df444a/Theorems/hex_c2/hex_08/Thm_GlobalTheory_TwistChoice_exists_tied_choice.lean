-- Prove2me | Theorems.hex_c2.hex_08.Thm_GlobalTheory_TwistChoice_exists_tied_choice
-- name    : GlobalTheory.TwistChoice.exists_tied_choice
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:45:48.772184+00:00
-- url     : https://prove2.me/theorems/c2086384-26cf-5c0f-aec5-31d793d0f43f
-- title:
--   Twist Choice: exists tied choice
-- statement:
--   The Twist Choice construction uses the exists tied choice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L368-L372
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L368-L372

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

theorem GlobalTheory.TwistChoice.exists_tied_choice (hc : ReadElsewhere D) {I : TwIn D} {t : TwPl D → TwPack D} {sd : D.what₂.places.Pl → Bool}
    (h : GoodData I t sd) (hr : ∀ w, RankTie (t w) (sd w.1) w.1)
    {ψ₀ : D.what₂.places.Pl → (G D.host.E D.nd.Om →* (D.what₂.LL)ˣ)} (hψ : IsCharOf t sd ψ₀) (hl : LocsCarry t sd ψ₀) :
    ∃ C : NChoice D, NChTie D C ∧ Records C t sd := by sorry
