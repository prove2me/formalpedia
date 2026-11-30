-- Prove2me | Theorems.hex_56.hex_7a.Thm_UpperTheory_Reformulated_B_LocallyConstantFunctions_locConst
-- name    : UpperTheory.Reformulated.B.LocallyConstantFunctions.locConst
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:12:39.884015+00:00
-- url     : https://prove2.me/theorems/567aa56c-2779-4754-be98-ff7ee7008462
-- title:
--   Locally Constant Functions: loc Const
-- statement:
--   The Locally Constant Functions construction uses the loc Const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LocallyConstantFunctions.lean#L3-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LocallyConstantFunctions.lean#L3-L15

import Mathlib
import Definitions.hex_5b.hex_24.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocallyConstantFunctions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.LocallyConstantFunctions.locConst :
    ∀ {Γ A : Type} [inst : Group Γ] [inst_1 : TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [inst_3 : Group A] (ψ : Γ →* A), IsOpen (↑ψ.ker : Set Γ) → IsLocallyConstant (⇑ψ : Γ → A) := by sorry
