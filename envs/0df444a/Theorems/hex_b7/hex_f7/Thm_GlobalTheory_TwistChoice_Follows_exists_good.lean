-- Prove2me | Theorems.hex_b7.hex_f7.Thm_GlobalTheory_TwistChoice_Follows_exists_good
-- name    : GlobalTheory.TwistChoice.Follows.exists_good
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:41:59.212492+00:00
-- url     : https://prove2.me/theorems/b7f744d5-c1f1-53d4-8241-e01547989725
-- title:
--   Follows: exists good
-- statement:
--   The Follows construction uses the exists good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L620-L625
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L620-L625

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

theorem GlobalTheory.TwistChoice.Follows.exists_good (h : Follows D₀ E₀ D E) (N₀ : D₀.ntw.Tw → ℕ) (S₀) :
    ∃ N S, ∀ (p₀ : TwPack D₀) (p : TwPack D), HEq p₀ p → GoodPack ⟨E₀, N₀, S₀⟩ p₀ → GoodPack ⟨E, N, S⟩ p := by sorry
