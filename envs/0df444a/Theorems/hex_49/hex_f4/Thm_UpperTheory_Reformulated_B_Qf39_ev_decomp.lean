-- Prove2me | Theorems.hex_49.hex_f4.Thm_UpperTheory_Reformulated_B_Qf39_ev_decomp
-- name    : UpperTheory.Reformulated.B.Qf39.ev_decomp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:25:47.283703+00:00
-- url     : https://prove2.me/theorems/49f4e33e-13d7-4371-8d95-ad4fee732043
-- title:
--   Qf39: ev decomp
-- statement:
--   The Qf39 construction uses the ev decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/EvDecomp.lean#L3-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/EvDecomp.lean#L3-L55

import Mathlib
import Definitions.hex_37.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EvDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qf39.ev_decomp :
    ∀ {O σ : Type} [inst : CommRing O] [inst_1 : Fintype σ]
    (f : MvPowerSeries σ O),
    ∃ (h : σ → MvPowerSeries σ O),
      f =
          (MvPowerSeries.C : O → MvPowerSeries σ O) ((MvPowerSeries.constantCoeff : MvPowerSeries σ O → O) f) +
            ∑ i : σ, MvPowerSeries.X i * h i ∧
        ∀ (i : σ),
          (MvPowerSeries.constantCoeff : MvPowerSeries σ O → O) (h i) =
            (MvPowerSeries.coeff fun₀ | i => (1 : ℕ) : MvPowerSeries σ O → O) f := by sorry
