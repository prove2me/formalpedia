-- Prove2me | Theorems.hex_b6.hex_a8.Thm_FirstPassageLinearTransport_clippedShellHeight_le_of_mem
-- name    : FirstPassageLinearTransport.clippedShellHeight_le_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T12:53:04.52184+00:00
-- url     : https://prove2.me/theorems/b6a86240-9537-5c9c-a14a-e1022a8a424d
-- title:
--   First Passage Linear Transport: clipped Shell Height le of mem
-- statement:
--   The First Passage Linear Transport construction uses the clipped Shell Height le of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/CriticalEndpointConsequences.lean#L394-L397
-- source:
--   https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/CriticalEndpointConsequences.lean#L394-L397

import Definitions.hex_56.hex_25.Def_FirstPassageLinearTransport_TimeoutEndpointNaturalDensity
import Definitions.hex_a0.hex_67.Def_FirstPassageLinearTransport_PolylogExceptionalCount
import Definitions.hex_c3.hex_c0.Def_FirstPassageLinearTransport_CriticalEndpointConsequences
set_option autoImplicit true
open FirstPassageLinearTransport
open Filter
open scoped Real Topology
noncomputable section

theorem FirstPassageLinearTransport.clippedShellHeight_le_of_mem
    (R : ℕ → ℝ) {M n : ℕ} (hn : n ∈ dyadicShell M) :
    clippedShellHeight R M ≤ R n := by sorry
