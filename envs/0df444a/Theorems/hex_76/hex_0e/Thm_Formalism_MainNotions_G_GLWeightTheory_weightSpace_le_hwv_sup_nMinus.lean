-- Prove2me | Theorems.hex_76.hex_0e.Thm_Formalism_MainNotions_G_GLWeightTheory_weightSpace_le_hwv_sup_nMinus
-- name    : Formalism.MainNotions.G.GLWeightTheory.weightSpace_le_hwv_sup_nMinus
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:43:52.550145+00:00
-- url     : https://prove2.me/theorems/760e87b5-ec90-5ee8-93a1-6b36483074a8
-- title:
--   GLWeight Theory: weight Space le hwv sup n Minus
-- statement:
--   The GLWeight Theory construction uses the weight Space le hwv sup n Minus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExtremalProjectorOfReducibility.lean#L19-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExtremalProjectorOfReducibility.lean#L19-L51

import Definitions.hex_f1.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FiltrationAdjointStable
import Definitions.hex_f8.hex_a9.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExtremalProjectorOfReducibility
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.weightSpace_le_hwv_sup_nMinus (D : Formalism.BasicNotions.D7) {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {n : ℕ} (E : GLOps n K V) (hE : IsGLRep E) (mu : Fin n → ℤ) :
    weightSp E mu ≤ highestWeightSpace E mu ⊔ (nMinus E ⊓ weightSp E mu) := by sorry
