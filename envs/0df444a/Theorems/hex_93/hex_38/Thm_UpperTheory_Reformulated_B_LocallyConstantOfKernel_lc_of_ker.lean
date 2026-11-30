-- Prove2me | Theorems.hex_93.hex_38.Thm_UpperTheory_Reformulated_B_LocallyConstantOfKernel_lc_of_ker
-- name    : UpperTheory.Reformulated.B.LocallyConstantOfKernel.lc_of_ker
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:25:11.816938+00:00
-- url     : https://prove2.me/theorems/93386884-d8f6-492d-81f8-84fcec439734
-- title:
--   Locally Constant Of Kernel: lc of ker
-- statement:
--   The Locally Constant Of Kernel construction uses the lc of ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LocallyConstantOfKernel.lean#L3-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LocallyConstantOfKernel.lean#L3-L16

import Mathlib
import Definitions.hex_52.hex_63.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocallyConstantOfKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.LocallyConstantOfKernel.lc_of_ker :
    ∀ {Γ C : Type} [inst : Group Γ]
    [inst_1 : TopologicalSpace Γ] [IsTopologicalGroup Γ] [inst_3 : Group C] (η : Γ →* C),
    IsOpen (↑η.ker : Set Γ) → IsLocallyConstant (⇑η : Γ → C) := by sorry
