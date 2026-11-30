-- Prove2me | Theorems.hex_ac.hex_41.Thm_UpperTheory_V_Lib_Small_mem_of_coeff
-- name    : UpperTheory.V.Lib.Small.mem_of_coeff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:29:05.692768+00:00
-- url     : https://prove2.me/theorems/ac415aa3-5440-4695-afb0-2417e93549a5
-- title:
--   Small: mem of coeff
-- statement:
--   The Small construction uses the mem of coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IntegralityNearIdentity/IsIntegralOfNormLe.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IntegralityNearIdentity/IsIntegralOfNormLe.lean#L10-L13

import Mathlib
import Definitions.hex_39.hex_fc.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemOfCoeff
import Definitions.hex_17.hex_ac.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EigenMem
import Definitions.hex_1d.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ProdMulMem
import Definitions.hex_86.hex_97.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsIntegralOfNormLe
import Definitions.hex_79.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLtOne
import Definitions.hex_e8.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IntegralityNearIdentity_IsIntegralOfNormLe
import Theorems.hex_5f.hex_89.Thm_UpperTheory_Reformulated_B_S1_mem_of_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Lib UpperTheory.V.Lib.Small

theorem UpperTheory.V.Lib.Small.mem_of_coeff {O σ ι : Type} [CommRing O] (I : Ideal (MvPowerSeries σ O)) (e : ι → σ) (s : Finset ι)
    (hs : ∀ i ∈ s, MvPowerSeries.X (e i) ∈ I) (f : MvPowerSeries σ O)
    (hf : ∀ n : σ →₀ ℕ, (∀ i ∈ s, n (e i) = 0) → MvPowerSeries.coeff n f = 0) : f ∈ I := by sorry
