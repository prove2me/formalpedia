-- Prove2me | Theorems.hex_89.hex_e8.Thm_GlobalTheory_CompanionTheory_GramCompact_isCompact_sphere
-- name    : GlobalTheory.CompanionTheory.GramCompact.isCompact_sphere
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:20:40.84454+00:00
-- url     : https://prove2.me/theorems/89e8bf94-a015-4ddb-85b7-fe5dc21aeec9
-- title:
--   Gram Compact: is Compact sphere
-- statement:
--   The Gram Compact construction uses the is Compact sphere property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsCompactSphere.lean#L37-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsCompactSphere.lean#L37-L51

import Mathlib
import Definitions.hex_09.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsCompactSphere
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped BigOperators ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GramCompact

theorem GlobalTheory.CompanionTheory.GramCompact.isCompact_sphere (m : Type) [Fintype m] :
    IsCompact {w : m → ℂ | ∑ k, ‖w k‖ ^ 2 = 1} := by sorry
