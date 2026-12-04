-- Prove2me | Theorems.hex_5b.hex_00.Thm_GlobalTheory_TwistChoice_pack_choiceOf
-- name    : GlobalTheory.TwistChoice.pack_choiceOf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:49:21.577044+00:00
-- url     : https://prove2.me/theorems/5b00f1b9-2e07-5053-a437-67cba83d6ae6
-- title:
--   Twist Choice: pack choice Of
-- statement:
--   The Twist Choice construction uses the pack choice Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L304-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L304-L307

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

theorem GlobalTheory.TwistChoice.pack_choiceOf (p : D.what₂.places.Pl → TwPack D) (b : D.what₂.places.Pl → Bool) (hr : ∀ w, ReadsAt (p w).1 (b w) w)
    (ρ : ∀ w, Reading (p w).1 (p w).2.2.1 (b w) w) (h : ∀ w, TwistedAt D w → RankTie (p w) (b w) w)
    (w : D.what₂.places.Pl) : NChoicePack (choiceOfPack p b hr ρ h) w = p w := by sorry
