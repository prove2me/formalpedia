-- Prove2me | Theorems.hex_c5.hex_da.Thm_FirstPassageLinearTransport_clippedShellHeight_pos
-- name    : FirstPassageLinearTransport.clippedShellHeight_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T12:53:17.089708+00:00
-- url     : https://prove2.me/theorems/c5da5128-25fa-4f61-9470-2b40ebed01aa
-- title:
--   First Passage Linear Transport: clipped Shell Height pos
-- statement:
--   The First Passage Linear Transport construction uses the clipped Shell Height pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/CriticalEndpointConsequences.lean#L388-L392
-- source:
--   https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/CriticalEndpointConsequences.lean#L388-L392

import Definitions.hex_56.hex_25.Def_FirstPassageLinearTransport_TimeoutEndpointNaturalDensity
import Definitions.hex_a0.hex_67.Def_FirstPassageLinearTransport_PolylogExceptionalCount
import Definitions.hex_c3.hex_c0.Def_FirstPassageLinearTransport_CriticalEndpointConsequences
set_option autoImplicit true
open FirstPassageLinearTransport
open Filter
open scoped Real Topology
noncomputable section

theorem FirstPassageLinearTransport.clippedShellHeight_pos
    {R : ℕ → ℝ} (hR : ∀ n, 0 < R n) (M : ℕ) :
    0 < clippedShellHeight R M := by sorry
