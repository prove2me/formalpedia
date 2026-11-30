-- Prove2me | Theorems.hex_8a.hex_19.Thm_FirstPassageLinearTransport_tendsto_shellRankRpow_atTop
-- name    : FirstPassageLinearTransport.tendsto_shellRankRpow_atTop
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T12:53:39.812891+00:00
-- url     : https://prove2.me/theorems/8a19ae54-4b55-5bd9-9e43-5294f6284242
-- title:
--   First Passage Linear Transport: tendsto shell Rank Rpow at Top
-- statement:
--   Every positive power of the shifted shell rank tends to infinity.
--
--   Source: https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/CriticalEndpointConsequences.lean#L486-L490
-- source:
--   https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/CriticalEndpointConsequences.lean#L486-L490

import Definitions.hex_56.hex_25.Def_FirstPassageLinearTransport_TimeoutEndpointNaturalDensity
import Definitions.hex_a0.hex_67.Def_FirstPassageLinearTransport_PolylogExceptionalCount
import Definitions.hex_c3.hex_c0.Def_FirstPassageLinearTransport_CriticalEndpointConsequences
set_option autoImplicit true
open FirstPassageLinearTransport
open Filter
open scoped Real Topology
noncomputable section

theorem FirstPassageLinearTransport.tendsto_shellRankRpow_atTop {N : ℝ} (hN : 0 < N) :
    Tendsto (fun M : ℕ => ((M : ℝ) + 2) ^ N) atTop atTop := by sorry
