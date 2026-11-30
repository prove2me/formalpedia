-- Prove2me | Theorems.hex_a2.hex_1b.Thm_FirstPassageLinearTransport_tendsto_sharpMovingRankBuffer_criticalMultiplierExponent
-- name    : FirstPassageLinearTransport.tendsto_sharpMovingRankBuffer_criticalMultiplierExponent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T12:51:54.290775+00:00
-- url     : https://prove2.me/theorems/a21bb106-3d69-54c7-8351-c4fbd971580d
-- title:
--   First Passage Linear Transport: tendsto sharp Moving Rank Buffer critical Multiplier Exponent
-- statement:
--   The First Passage Linear Transport construction uses the tendsto sharp Moving Rank Buffer critical Multiplier Exponent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/CriticalEndpointConsequences.lean#L197-L214
-- source:
--   https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/CriticalEndpointConsequences.lean#L197-L214

import Definitions.hex_56.hex_25.Def_FirstPassageLinearTransport_TimeoutEndpointNaturalDensity
import Definitions.hex_a0.hex_67.Def_FirstPassageLinearTransport_PolylogExceptionalCount
import Definitions.hex_c3.hex_c0.Def_FirstPassageLinearTransport_CriticalEndpointConsequences
set_option autoImplicit true
open FirstPassageLinearTransport
open Filter
open scoped Real Topology
noncomputable section

theorem FirstPassageLinearTransport.tendsto_sharpMovingRankBuffer_criticalMultiplierExponent
    {U : ℕ → ℝ} (hUpos : ∀ n, 0 < U n)
    (hU : Tendsto U atTop atTop) :
    Tendsto (sharpMovingRankBuffer (criticalMultiplierExponent U))
      atTop atTop := by sorry
