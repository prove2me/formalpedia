-- Prove2me | Theorems.hex_96.hex_11.Thm_CrystallineSemistableComparison_Pb_EtaleIntegralityFacts_irreducibleSpace_of_connected_of_locally
-- name    : CrystallineSemistableComparison.Pb.EtaleIntegralityFacts.irreducibleSpace_of_connected_of_locally
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:26:37.634812+00:00
-- url     : https://prove2.me/theorems/96117548-ee86-5fc6-94fa-a5ca450c2044
-- title:
--   Etale Integrality Facts: irreducible Space of connected of locally
-- statement:
--   The Etale Integrality Facts construction uses the irreducible Space of connected of locally property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/IrreducibleSpaceOfConnectedOfLocally.lean#L7-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/IrreducibleSpaceOfConnectedOfLocally.lean#L7-L23

import Mathlib
import Definitions.hex_de.hex_a6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IrreducibleSpaceOfConnectedOfLocally
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.EtaleIntegralityFacts

theorem CrystallineSemistableComparison.Pb.EtaleIntegralityFacts.irreducibleSpace_of_connected_of_locally {α : Type*} [TopologicalSpace α] [ConnectedSpace α]
    (h : ∀ x : α, ∃ U : Set α, IsOpen U ∧ x ∈ U ∧ IsIrreducible U) : IrreducibleSpace α := by sorry
