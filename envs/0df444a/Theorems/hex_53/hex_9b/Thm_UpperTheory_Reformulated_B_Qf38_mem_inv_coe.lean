-- Prove2me | Theorems.hex_53.hex_9b.Thm_UpperTheory_Reformulated_B_Qf38_mem_inv_coe
-- name    : UpperTheory.Reformulated.B.Qf38.mem_inv_coe
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:19:56.86571+00:00
-- url     : https://prove2.me/theorems/539bdc3c-1bc8-58b5-a540-704521b97013
-- title:
--   Qf38: mem inv coe
-- statement:
--   The Qf38 construction uses the mem inv coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MemInvCoe.lean#L7-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MemInvCoe.lean#L7-L26

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_a0.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ConjEMemHostFIff
import Definitions.hex_d3.hex_78.Def_Formalism_LocalRingCardinality_Params
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_9b.hex_a7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemInvCoe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qf38.mem_inv_coe :
    ∀ (D : Formalism.BasicNotions.D7) {J : Ideal (NumberField.RingOfIntegers D.host.E)},
    J ≠ ⊥ →
      ∀ (x : D.host.E),
        x ∈ (↑J : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers D.host.E)) D.host.E)⁻¹ ↔
          ∀ y ∈ J,
            ∃ (o : NumberField.RingOfIntegers D.host.E),
              (↑o : D.host.E) =
                x *
                  (↑y :
                    D.host.E) := by sorry
