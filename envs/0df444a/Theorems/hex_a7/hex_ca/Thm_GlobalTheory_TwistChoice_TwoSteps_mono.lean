-- Prove2me | Theorems.hex_a7.hex_ca.Thm_GlobalTheory_TwistChoice_TwoSteps_mono
-- name    : GlobalTheory.TwistChoice.TwoSteps.mono
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:43:16.41303+00:00
-- url     : https://prove2.me/theorems/a7cadb36-5ec3-5629-b2a1-c5a98c51f4e8
-- title:
--   Two Steps: mono
-- statement:
--   The Two Steps construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L696-L699
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L696-L699

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono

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

theorem GlobalTheory.TwistChoice.TwoSteps.mono {𝓡 𝓡' : ∀ D₁ : D7, IntegralHeckeForms.XD D₁ → Set (TwPack D₁) → Prop} {A : Finset ℕ} (h : TwoSteps 𝓡 A D₀ E₀)
    (h' : ∀ D₁ E₁ V, 𝓡 D₁ E₁ V → 𝓡' D₁ E₁ V) : TwoSteps 𝓡' A D₀ E₀ := by sorry
