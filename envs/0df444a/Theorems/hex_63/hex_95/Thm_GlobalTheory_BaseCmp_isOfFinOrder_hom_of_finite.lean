-- Prove2me | Theorems.hex_63.hex_95.Thm_GlobalTheory_BaseCmp_isOfFinOrder_hom_of_finite
-- name    : GlobalTheory.BaseCmp.isOfFinOrder_hom_of_finite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T09:45:46.993287+00:00
-- url     : https://prove2.me/theorems/63957113-b3af-5d8c-8a24-47758d8eca35
-- title:
--   Base Cmp: is Of Fin Order hom of finite
-- statement:
--   The Base Cmp construction uses the is Of Fin Order hom of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelCharacterFiniteOrderDefiniteForms.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelCharacterFiniteOrderDefiniteForms.lean#L17-L18

import Mathlib
import Definitions.hex_df.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NabBaseChange
import Definitions.hex_3d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelCharacterApplyEqLevelFunctionSwap
import Definitions.hex_9e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterFiniteOrderDefiniteForms
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism.L2.DIV NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.BaseCmp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.BaseCmp.isOfFinOrder_hom_of_finite {G : Type} [Group G] [Finite G] (f : G →* ℂˣ) (g : G) : IsOfFinOrder (f g) := by sorry
