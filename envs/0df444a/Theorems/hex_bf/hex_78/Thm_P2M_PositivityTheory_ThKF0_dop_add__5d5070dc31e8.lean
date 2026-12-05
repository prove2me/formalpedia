-- Prove2me | Theorems.hex_bf.hex_78.Thm_P2M_PositivityTheory_ThKF0_dop_add__5d5070dc31e8
-- name    : P2M_PositivityTheory_ThKF0_dop_add__5d5070dc31e8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:17:26.942056+00:00
-- url     : https://prove2.me/theorems/bf785f93-79ed-51c5-968c-2ad4f7e2042c
-- title:
--   P2 M Positivity Theory Th KF0 dop add  5d5070dc31e8: P2 M Positivity Theory Th KF0 dop add  5d5070dc31e8
-- statement:
--   The P2 M Positivity Theory Th KF0 dop add  5d5070dc31e8 construction uses the P2 M Positivity Theory Th KF0 dop add  5d5070dc31e8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/ExistsGaussBox.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/ExistsGaussBox.lean#L38-L41

import Definitions.hex_66.hex_20.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_AdaptC
import Definitions.hex_1e.hex_be.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_NormIteratedFDerivIdLeOneAdd
import Definitions.hex_8f.hex_6e.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ExistsGaussBox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap
open PositivityTheory PositivityTheory.ThKF0
open PositivityTheory.Mix.Adapt Lib
variable {A κ κ₀ κ₁ : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [Fintype κ] [Fintype κ₀] [Fintype κ₁] (ε : κ ≃ κ₀ ⊕ κ₁)

theorem P2M_PositivityTheory_ThKF0_dop_add__5d5070dc31e8 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (a : V) (L : V →L[ℝ] ℝ) (f g : 𝓢(V, ℂ)) :
    dop a L (f + g) = dop a L f + dop a L g := by sorry

alias «PositivityTheory».«ThKF0».«dop_add'» := P2M_PositivityTheory_ThKF0_dop_add__5d5070dc31e8
