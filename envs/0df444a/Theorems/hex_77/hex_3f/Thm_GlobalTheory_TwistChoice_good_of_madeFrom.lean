-- Prove2me | Theorems.hex_77.hex_3f.Thm_GlobalTheory_TwistChoice_good_of_madeFrom
-- name    : GlobalTheory.TwistChoice.good_of_madeFrom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:49:21.536325+00:00
-- url     : https://prove2.me/theorems/773fa162-5bff-540e-b93a-b06b10f04f28
-- title:
--   Twist Choice: good of made From
-- statement:
--   The Twist Choice construction uses the good of made From property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L631-L643
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L631-L643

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

theorem GlobalTheory.TwistChoice.good_of_madeFrom {N₀ : D₀.ntw.Tw → ℕ} {A : Finset ℕ} {C : NChoice D} (hI : FirstInputs D₀ E₀ N₀)
    (h : MadeFrom D₀ E₀ N₀ A D C E) (ht : NChTie D C) (hG : IsGalois ℚ ↥D.LL0) :
    TwConjAt D C ∧ ∃ N S, TwGoodAt D C ⟨E, N, S⟩ := by sorry
