-- Prove2me | Theorems.hex_ab.hex_6d.Thm_UpperTheory_Reformulated_B_PowerSeriesMemSpanIndexedVariables_ep_odd_span_X
-- name    : UpperTheory.Reformulated.B.PowerSeriesMemSpanIndexedVariables.ep_odd_span_X
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:25:42.854735+00:00
-- url     : https://prove2.me/theorems/ab6dd93b-d3d1-4ebc-8f9a-ef91b82b6809
-- title:
--   Power Series Mem Span Indexed Variables: ep odd span X
-- statement:
--   The Power Series Mem Span Indexed Variables construction uses the ep odd span X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/OddSpanVariable.lean#L3-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/OddSpanVariable.lean#L3-L41

import Mathlib
import Definitions.hex_37.hex_30.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_OddSpanVariable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.PowerSeriesMemSpanIndexedVariables.ep_odd_span_X :
    ∀ {O σ ι : Type} [inst : CommRing O] (e : ι → σ) (s : Finset ι)
    (f : MvPowerSeries σ O),
    (∀ (n : σ →₀ ℕ),
        (∀ i ∈ s, (n : σ → ℕ) (e i) = (0 : ℕ)) → (MvPowerSeries.coeff n : MvPowerSeries σ O → O) f = (0 : O)) →
      f ∈ Ideal.span (Set.range fun (i : ι) ↦ MvPowerSeries.X (e i)) := by sorry
