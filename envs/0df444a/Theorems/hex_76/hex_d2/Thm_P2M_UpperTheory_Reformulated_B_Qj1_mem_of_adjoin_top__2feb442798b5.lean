-- Prove2me | Theorems.hex_76.hex_d2.Thm_P2M_UpperTheory_Reformulated_B_Qj1_mem_of_adjoin_top__2feb442798b5
-- name    : P2M_UpperTheory_Reformulated_B_Qj1_mem_of_adjoin_top__2feb442798b5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T09:37:44.094172+00:00
-- url     : https://prove2.me/theorems/76d21e92-d8bb-5806-8e41-414e44070b21
-- title:
--   P2 M Upper Theory Reformulated B Qj1 mem of adjoin top  2feb442798b5: P2 M Upper Theory Reformulated B Qj1 mem of adjoin top  2feb442798b5
-- statement:
--   The P2 M Upper Theory Reformulated B Qj1 mem of adjoin top  2feb442798b5 construction uses the P2 M Upper Theory Reformulated B Qj1 mem of adjoin top  2feb442798b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MemOfAdjoinTop.lean#L3-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MemOfAdjoinTop.lean#L3-L21

import Mathlib
import Definitions.hex_dc.hex_6f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemOfAdjoinTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_Qj1_mem_of_adjoin_top__2feb442798b5.{u_2} :
    ∀ {l : ℕ}
    [inst : Fact (Nat.Prime l)] {K : Type u_2} [inst_1 : Field K] [inst_2 : CharZero K] {S : Set K},
    Algebra.adjoin ℚ S = ⊤ →
      ∀ (j : K →+* PadicAlgCl l) (F : IntermediateField ℚ_[l] (PadicAlgCl l)),
        (∀ s ∈ S, (j : K → PadicAlgCl l) s ∈ F) → ∀ (x : K), (j : K → PadicAlgCl l) x ∈ F := by sorry

alias «UpperTheory».«Reformulated».«B».«Qj1».«mem_of_adjoin_top».«» := P2M_UpperTheory_Reformulated_B_Qj1_mem_of_adjoin_top__2feb442798b5
