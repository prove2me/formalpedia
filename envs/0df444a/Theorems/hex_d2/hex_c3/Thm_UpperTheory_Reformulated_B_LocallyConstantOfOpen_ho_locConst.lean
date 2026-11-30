-- Prove2me | Theorems.hex_d2.hex_c3.Thm_UpperTheory_Reformulated_B_LocallyConstantOfOpen_ho_locConst
-- name    : UpperTheory.Reformulated.B.LocallyConstantOfOpen.ho_locConst
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:25:22.816609+00:00
-- url     : https://prove2.me/theorems/d2c3dc07-1987-4b0f-b390-8d541776be9a
-- title:
--   Locally Constant Of Open: ho loc Const
-- statement:
--   The Locally Constant Of Open construction uses the ho loc Const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LocallyConstantOfOpen.lean#L3-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LocallyConstantOfOpen.lean#L3-L16

import Mathlib
import Definitions.hex_7e.hex_90.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocallyConstantOfOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.LocallyConstantOfOpen.ho_locConst :
    ∀ {Γ A : Type} [inst : Group Γ] [inst_1 : TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [inst_3 : Group A] (ψ : Γ →* A), IsOpen (↑ψ.ker : Set Γ) → IsLocallyConstant (⇑ψ : Γ → A) := by sorry
