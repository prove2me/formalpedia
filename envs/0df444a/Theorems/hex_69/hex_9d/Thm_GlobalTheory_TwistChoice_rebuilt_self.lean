-- Prove2me | Theorems.hex_69.hex_9d.Thm_GlobalTheory_TwistChoice_rebuilt_self
-- name    : GlobalTheory.TwistChoice.rebuilt_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:23:45.439384+00:00
-- url     : https://prove2.me/theorems/699dd1f5-6c57-424a-a2a4-9de412bfc85b
-- title:
--   Twist Choice: rebuilt self
-- statement:
--   The Twist Choice construction uses the rebuilt self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L707-L710
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L707-L710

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
variable {D₀ D₁ : D7} {E₀ : IntegralHeckeForms.XD D₀} {E₁ : IntegralHeckeForms.XD D₁} {E : IntegralHeckeForms.XD D}

theorem GlobalTheory.TwistChoice.rebuilt_self {C : NChoice D} (E : IntegralHeckeForms.XD D) (ht : NChTie D C) {t : TwPl D → TwPack D} {sd : D.what₂.places.Pl → Bool}
    (h : Records C t sd) : SameExport D D ∧ SameField D D ∧ HEq E.Dat0 E.Dat0 ∧ NChTie D C ∧
      ∀ (w₁ : TwPl D) (w : D.what₂.places.Pl), HEq w₁.1 w → HEq (t w₁) (NChoicePack C w) ∧ sd w₁.1 = C.sd w := by sorry
