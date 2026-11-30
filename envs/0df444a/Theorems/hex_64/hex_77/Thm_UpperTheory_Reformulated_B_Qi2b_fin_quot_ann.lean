-- Prove2me | Theorems.hex_64.hex_77.Thm_UpperTheory_Reformulated_B_Qi2b_fin_quot_ann
-- name    : UpperTheory.Reformulated.B.Qi2b.fin_quot_ann
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:50.244084+00:00
-- url     : https://prove2.me/theorems/647717c8-ca65-4f78-85cb-42036b7a1bd8
-- title:
--   Qi2b: fin quot ann
-- statement:
--   The Qi2b construction uses the fin quot ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FinQuotAnn.lean#L3-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FinQuotAnn.lean#L3-L22

import Mathlib
import Definitions.hex_d8.hex_46.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FinQuotAnn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qi2b.fin_quot_ann :
    ∀ {Λ R M : Type} [inst : CommRing Λ] [IsNoetherianRing Λ]
    [inst_2 : CommRing R] [inst_3 : Algebra Λ R] [inst_4 : AddCommGroup M] [inst_5 : _root_.Module R M]
    [inst_6 : _root_.Module Λ M] [IsScalarTower Λ R M] [Module.Finite Λ M],
    Module.Finite Λ (R ⧸ Module.annihilator R M) := by sorry
