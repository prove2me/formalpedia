-- Prove2me | Theorems.hex_9c.hex_50.Thm_UpperTheory_Reformulated_B_LocallyConstantOpenPreimage_lc_of_open
-- name    : UpperTheory.Reformulated.B.LocallyConstantOpenPreimage.lc_of_open
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:25:14.651263+00:00
-- url     : https://prove2.me/theorems/9c50ff73-4d8e-5ca6-9658-26313385f5e4
-- title:
--   Locally Constant Open Preimage: lc of open
-- statement:
--   The Locally Constant Open Preimage construction uses the lc of open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LocallyConstantOpenPreimage.lean#L3-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LocallyConstantOpenPreimage.lean#L3-L15

import Mathlib
import Definitions.hex_cc.hex_06.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocallyConstantOpenPreimage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.LocallyConstantOpenPreimage.lc_of_open :
    ∀ {Γ A : Type} [inst : Group Γ] [inst_1 : TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [inst_3 : Group A] (ψ : Γ →* A), IsOpen (↑ψ.ker : Set Γ) → IsLocallyConstant (⇑ψ : Γ → A) := by sorry
