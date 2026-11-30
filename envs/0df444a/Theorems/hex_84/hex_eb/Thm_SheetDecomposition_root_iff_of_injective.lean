-- Prove2me | Theorems.hex_84.hex_eb.Thm_SheetDecomposition_root_iff_of_injective
-- name    : SheetDecomposition.root_iff_of_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:02:54.635534+00:00
-- url     : https://prove2.me/theorems/84eb216d-c7a2-5956-9634-1c119f83a2c4
-- title:
--   Sheet Decomposition: root iff of injective
-- statement:
--   The Sheet Decomposition construction uses the root iff of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/RootBr.lean#L60-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/RootBr.lean#L60-L80

import Definitions.hex_56.hex_be.Def_Development_WeilBound_CoreStatements_VolumeEquality_RootBranches
import Definitions.hex_d5.hex_93.Def_Development_WeilBound_CoreStatements_VolumeEquality_RootBr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open Filter Topology Polynomial

theorem SheetDecomposition.root_iff_of_injective {d : ℕ} (a : Fin d → ℂ) (r : Fin d → ℂ) (hr : Function.Injective r)
    (h : ∀ i, (monicOf a).IsRoot (r i)) (x : ℂ) : (monicOf a).IsRoot x ↔ ∃ i, x = r i := by sorry
