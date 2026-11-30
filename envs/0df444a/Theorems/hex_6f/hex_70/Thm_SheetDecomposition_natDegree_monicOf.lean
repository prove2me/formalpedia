-- Prove2me | Theorems.hex_6f.hex_70.Thm_SheetDecomposition_natDegree_monicOf
-- name    : SheetDecomposition.natDegree_monicOf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:02:46.742706+00:00
-- url     : https://prove2.me/theorems/6f70d6a1-156d-535e-9eca-982cddbcaee4
-- title:
--   Sheet Decomposition: nat Degree monic Of
-- statement:
--   The Sheet Decomposition construction uses the nat Degree monic Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/RootBr.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/RootBr.lean#L18-L23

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

theorem SheetDecomposition.natDegree_monicOf {d : ℕ} (a : Fin d → ℂ) : (monicOf a).natDegree = d := by sorry
