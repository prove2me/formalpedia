-- Prove2me | Theorems.hex_5c.hex_ac.Thm_Formalism_MainNotions_G_GLWeightTheory_v2con_glAct_eq
-- name    : Formalism.MainNotions.G.GLWeightTheory.v2con_glAct_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:44:15.599598+00:00
-- url     : https://prove2.me/theorems/5cac0993-bf8d-4945-a639-c87fd24b82d0
-- title:
--   GLWeight Theory: v2con gl Act eq
-- statement:
--   The GLWeight Theory construction uses the v2con gl Act eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/V2conSumApply.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/V2conSumApply.lean#L30-L35

import Definitions.hex_63.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_StableSubspaceCompleteReducibility
import Definitions.hex_49.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_V2conSumApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.v2con_glAct_eq {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {n : ℕ} (LL : Letters ι) (S : Set ι)
    (a b : Fin n) (F : MvPolynomial (ι × Fin n) R) : glAct R LL S a b F = letterPolarizationDerivation R LL S a b F := by sorry
