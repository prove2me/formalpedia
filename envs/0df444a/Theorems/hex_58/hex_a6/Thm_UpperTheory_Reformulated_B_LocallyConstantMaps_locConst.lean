-- Prove2me | Theorems.hex_58.hex_a6.Thm_UpperTheory_Reformulated_B_LocallyConstantMaps_locConst
-- name    : UpperTheory.Reformulated.B.LocallyConstantMaps.locConst
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:25:13.991068+00:00
-- url     : https://prove2.me/theorems/58a6e52e-4583-55bb-abed-167f500bb46c
-- title:
--   Locally Constant Maps: loc Const
-- statement:
--   The Locally Constant Maps construction uses the loc Const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LocallyConstantMaps.lean#L3-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LocallyConstantMaps.lean#L3-L15

import Mathlib
import Definitions.hex_d8.hex_d9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocallyConstantMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.LocallyConstantMaps.locConst :
    ∀ {Γ A : Type} [inst : Group Γ] [inst_1 : TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [inst_3 : Group A] (ψ : Γ →* A), IsOpen (↑ψ.ker : Set Γ) → IsLocallyConstant (⇑ψ : Γ → A) := by sorry
