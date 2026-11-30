-- Prove2me | Theorems.hex_73.hex_48.Thm_CollatzEndpointTransport_FixedTotal_card_centralDiscardedSourceSet_le
-- name    : CollatzEndpointTransport.FixedTotal.card_centralDiscardedSourceSet_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T09:04:56.245319+00:00
-- url     : https://prove2.me/theorems/73486620-7918-4838-a376-af34dda17b89
-- title:
--   Fixed Total: card central Discarded Source Set le
-- statement:
--   The discarded central source is bounded by a geometric late-offset
--   remainder and one exact whole-shell parity tail.
--
--   Source: https://github.com/shaikidris/CollatzEndpointTransport-Palomar/blob/9505e8fd59f2b49a2dad269436766319c57b4012/CollatzEndpointTransport/Linear/CentralRenyiShell.lean#L1006-L1039
-- source:
--   https://github.com/shaikidris/CollatzEndpointTransport-Palomar/blob/9505e8fd59f2b49a2dad269436766319c57b4012/CollatzEndpointTransport/Linear/CentralRenyiShell.lean#L1006-L1039

import Definitions.hex_0d.hex_16.Def_CollatzEndpointTransport_Linear_CentralRenyiReverse
import Definitions.hex_b2.hex_33.Def_CollatzEndpointTransport_Linear_FiniteFiberMixture
import Definitions.hex_ca.hex_33.Def_CollatzEndpointTransport_Linear_FixedTotalActualEndpointMoment
import Definitions.hex_a0.hex_fb.Def_CollatzEndpointTransport_Common_TerrasPrefixEvents
import Definitions.hex_af.hex_50.Def_CollatzEndpointTransport_Linear_CentralRenyiShell
set_option autoImplicit false
set_option maxHeartbeats 4000000
open CollatzEndpointTransport
open CollatzEndpointTransport.FixedTotal
open Nat Finset
open scoped Real
noncomputable section

theorem CollatzEndpointTransport.FixedTotal.card_centralDiscardedSourceSet_le
    {M K : ℕ} {theta eta : ℝ}
    (hKM : K ≤ M)
    (heta0 : 0 < eta) (hetaHalf : eta ≤ 1 / 2)
    (hK : (K : ℝ) ≤ eta * M / 8)
    (hetaM : 4 ≤ eta * M)
    (hstartup : ∀ N : ℕ, M - K ≤ N → N ≤ M →
      1 < N ∧
      (1 / 2 - eta) * N > 1 / 2 ∧
      2 * eta ≤ centralRenyiGap theta eta * ((N : ℝ) - 1) ∧
      (1 / 2 : ℝ) ≤
        (Real.log 2 / Real.log 3 - (1 / 2 + eta)) * N) :
    (centralDiscardedSourceSet M theta eta).card ≤
      (sourceLateFirstOdd M K).card +
        (sourceParityTail M (eta / 4)).card := by sorry
