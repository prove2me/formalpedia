-- Prove2me | Theorems.hex_d0.hex_84.Thm_UpperTheory_Reformulated_B_PartialFiltrationCoeff_part_filt_coeff
-- name    : UpperTheory.Reformulated.B.PartialFiltrationCoeff.part_filt_coeff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:14:50.171376+00:00
-- url     : https://prove2.me/theorems/d0842eba-d799-4de1-9733-6f3dd21cbb80
-- title:
--   Partial Filtration Coeff: part filt coeff
-- statement:
--   The Partial Filtration Coeff construction uses the part filt coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/PartialFiltrationCoeff.lean#L3-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/PartialFiltrationCoeff.lean#L3-L41

import Mathlib
import Definitions.hex_ec.hex_ec.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PartialFiltrationCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.PartialFiltrationCoeff.part_filt_coeff :
    ∀ {O σ : Type} [inst : CommRing O]
    [inst_1 : IsLocalRing O] (M : ℕ),
    ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ O) ^ M,
      ∀ (n : σ →₀ ℕ),
        (MvPowerSeries.coeff n : MvPowerSeries σ O → O) f ∈
          IsLocalRing.maximalIdeal O ^ (M - (Finsupp.degree : (σ →₀ ℕ) → ℕ) n) := by sorry
