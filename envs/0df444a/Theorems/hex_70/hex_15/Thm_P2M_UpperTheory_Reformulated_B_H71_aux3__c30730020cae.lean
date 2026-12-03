-- Prove2me | Theorems.hex_70.hex_15.Thm_P2M_UpperTheory_Reformulated_B_H71_aux3__c30730020cae
-- name    : P2M_UpperTheory_Reformulated_B_H71_aux3__c30730020cae
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T21:30:04.00282+00:00
-- url     : https://prove2.me/theorems/7015ca2f-32d6-5b4a-b05b-a1a43539c127
-- title:
--   P2 M Upper Theory Reformulated B H71 aux3  c30730020cae: P2 M Upper Theory Reformulated B H71 aux3  c30730020cae
-- statement:
--   The P2 M Upper Theory Reformulated B H71 aux3  c30730020cae construction uses the P2 M Upper Theory Reformulated B H71 aux3  c30730020cae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MapTor.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MapTor.lean#L16-L23

import Mathlib
import Definitions.hex_94.hex_e9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MapTor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_H71_aux3__c30730020cae.{u_1} :
    ∀ {R : Type u_1} [inst : CommRing R] (t : Rˣ),
      ((Matrix.diagonal fun (i : Fin (3 : ℕ)) ↦ (↑(t ^ UpperTheory.Reformulated.B.H71.wt1 i)⁻¹ : R)) *
          Matrix.diagonal fun (i : Fin (3 : ℕ)) ↦ (↑(t ^ UpperTheory.Reformulated.B.H71.wt1 i) : R)) =
        (1 : Matrix (Fin (3 : ℕ)) (Fin (3 : ℕ)) R) := by sorry

alias «UpperTheory».«Reformulated».«B».«H71».«aux3».«» := P2M_UpperTheory_Reformulated_B_H71_aux3__c30730020cae
