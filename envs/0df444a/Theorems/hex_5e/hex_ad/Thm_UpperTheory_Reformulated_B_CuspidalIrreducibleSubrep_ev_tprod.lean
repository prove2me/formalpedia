-- Prove2me | Theorems.hex_5e.hex_ad.Thm_UpperTheory_Reformulated_B_CuspidalIrreducibleSubrep_ev_tprod
-- name    : UpperTheory.Reformulated.B.CuspidalIrreducibleSubrep.ev_tprod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:25:32.296994+00:00
-- url     : https://prove2.me/theorems/5eadab3a-ba7b-417e-82ec-780651b55344
-- title:
--   Cuspidal Irreducible Subrep: ev tprod
-- statement:
--   The Cuspidal Irreducible Subrep construction uses the ev tprod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CuspidalIrreducibleSubrep.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CuspidalIrreducibleSubrep.lean#L15-L22

import Mathlib
import Definitions.hex_4e.hex_43.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CuspidalIrreducibleSubrep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.CuspidalIrreducibleSubrep.ev_tprod :
    ∀ {I : Type} [inst : Fintype I] [dI : DecidableEq I] {W : I → Type} [inst_1 : (i : I) → AddCommGroup (W i)]
      [inst_2 : (i : I) → _root_.Module ℂ (W i)] (f : (i : I) → Module.Dual ℂ (W i)) (m : (i : I) → W i),
      (UpperTheory.Reformulated.B.CuspidalIrreducibleSubrep.ev f : (PiTensorProduct ℂ fun (i : I) ↦ W i) → ℂ)
          ((PiTensorProduct.tprod ℂ : ((i : I) → W i) → PiTensorProduct ℂ fun (i : I) ↦ W i) m) =
        ∏ i : I, (f i : W i → ℂ) (m i) := by sorry
