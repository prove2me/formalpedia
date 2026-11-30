-- Prove2me | Theorems.hex_5f.hex_89.Thm_UpperTheory_Reformulated_B_S1_mem_of_coeff
-- name    : UpperTheory.Reformulated.B.S1.mem_of_coeff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:57:44.385832+00:00
-- url     : https://prove2.me/theorems/5f89b71b-02df-420b-80ee-722c1e24c0b2
-- title:
--   S1: mem of coeff
-- statement:
--   The S1 construction uses the mem of coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MemOfCoeff.lean#L5-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MemOfCoeff.lean#L5-L37

import Mathlib
import Definitions.hex_39.hex_fc.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemOfCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Reformulated UpperTheory.Reformulated.B UpperTheory.Reformulated.B.S1

theorem UpperTheory.Reformulated.B.S1.mem_of_coeff {O σ ι : Type} [CommRing O] (I : Ideal (MvPowerSeries σ O)) (e : ι → σ) (s : Finset ι)
    (hs : ∀ i ∈ s, MvPowerSeries.X (e i) ∈ I) (f : MvPowerSeries σ O)
    (hf : ∀ n : σ →₀ ℕ, (∀ i ∈ s, n (e i) = 0) → MvPowerSeries.coeff n f = 0) : f ∈ I := by sorry
