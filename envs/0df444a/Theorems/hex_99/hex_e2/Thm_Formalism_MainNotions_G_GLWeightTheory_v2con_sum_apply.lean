-- Prove2me | Theorems.hex_99.hex_e2.Thm_Formalism_MainNotions_G_GLWeightTheory_v2con_sum_apply
-- name    : Formalism.MainNotions.G.GLWeightTheory.v2con_sum_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:38:16.972513+00:00
-- url     : https://prove2.me/theorems/99e2555f-1d6a-43a0-b038-7a6eb3df00a3
-- title:
--   GLWeight Theory: v2con sum apply
-- statement:
--   The GLWeight Theory construction uses the v2con sum apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/V2conSumApply.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/V2conSumApply.lean#L21-L28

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

theorem Formalism.MainNotions.G.GLWeightTheory.v2con_sum_apply {R : Type*} [CommRing R] {σ : Type*} {α : Type*} (s : Finset α)
    (f : α → Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) (F : MvPolynomial σ R) :
    (∑ i ∈ s, f i) F = ∑ i ∈ s, f i F := by sorry
