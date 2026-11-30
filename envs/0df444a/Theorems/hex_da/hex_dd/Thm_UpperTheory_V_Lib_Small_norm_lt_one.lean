-- Prove2me | Theorems.hex_da.hex_dd.Thm_UpperTheory_V_Lib_Small_norm_lt_one
-- name    : UpperTheory.V.Lib.Small.norm_lt_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:20:51.049486+00:00
-- url     : https://prove2.me/theorems/dadd2a0c-2127-4796-b9fc-24467ac5f137
-- title:
--   Small: norm lt one
-- statement:
--   The Small construction uses the norm lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IntegralityNearIdentity/IsIntegralOfNormLe.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IntegralityNearIdentity/IsIntegralOfNormLe.lean#L28-L30

import Mathlib
import Definitions.hex_39.hex_fc.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemOfCoeff
import Definitions.hex_17.hex_ac.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EigenMem
import Definitions.hex_1d.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ProdMulMem
import Definitions.hex_86.hex_97.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsIntegralOfNormLe
import Definitions.hex_79.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLtOne
import Definitions.hex_e8.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IntegralityNearIdentity_IsIntegralOfNormLe
import Theorems.hex_cc.hex_a4.Thm_UpperTheory_Reformulated_B_NormLtOne_norm_lt_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Lib UpperTheory.V.Lib.Small

theorem UpperTheory.V.Lib.Small.norm_lt_one {l : ℕ} [Fact l.Prime] {R : Type} [CommRing R] [IsLocalRing R] [Algebra ℤ_[l] R]
    (y : R →ₐ[ℤ_[l]] PadicAlgCl l) (a : R) (ha : a ∈ IsLocalRing.maximalIdeal R) : ‖y a‖ < 1 := by sorry
