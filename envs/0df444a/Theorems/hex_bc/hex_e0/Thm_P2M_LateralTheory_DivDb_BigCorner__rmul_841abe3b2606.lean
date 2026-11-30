-- Prove2me | Theorems.hex_bc.hex_e0.Thm_P2M_LateralTheory_DivDb_BigCorner__rmul_841abe3b2606
-- name    : P2M_LateralTheory_DivDb_BigCorner__rmul_841abe3b2606
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:50:31.802701+00:00
-- url     : https://prove2.me/theorems/bce086d2-0fa5-5b91-afe7-ec2b89afcd41
-- title:
--   P2 M Lateral Theory Div Db Big Corner  rmul 841abe3b2606: P2 M Lateral Theory Div Db Big Corner  rmul 841abe3b2606
-- statement:
--   The P2 M Lateral Theory Div Db Big Corner  rmul 841abe3b2606 construction uses the P2 M Lateral Theory Div Db Big Corner  rmul 841abe3b2606 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/BigCorner2.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/BigCorner2.lean#L14-L14

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_b0.hex_11.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormalizedMatrixSpan
import Definitions.hex_42.hex_55.Def_Development_EtaleCohomology_DivisorCycles_BigCorner2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.BigCorner₂
open LateralTheory.DivDb
variable {Γ C : Type} [Group Γ] [Field C] {N n : ℕ}

theorem P2M_LateralTheory_DivDb_BigCorner__rmul_841abe3b2606 (ρ : Γ →* GL (Fin N) C) (g h : Γ) : (ρ (g * h) : Mat C N) = ρ g * ρ h := by sorry

alias «LateralTheory».«DivDb».«BigCorner₂».«rmul» := P2M_LateralTheory_DivDb_BigCorner__rmul_841abe3b2606
