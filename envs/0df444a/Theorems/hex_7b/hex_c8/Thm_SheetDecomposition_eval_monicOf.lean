-- Prove2me | Theorems.hex_7b.hex_c8.Thm_SheetDecomposition_eval_monicOf
-- name    : SheetDecomposition.eval_monicOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:02:53.970266+00:00
-- url     : https://prove2.me/theorems/7bc886f1-d093-5593-af5e-8adc1870b35a
-- title:
--   Sheet Decomposition: eval monic Of
-- statement:
--   The Sheet Decomposition construction uses the eval monic Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/RootBr.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/RootBr.lean#L9-L10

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

theorem SheetDecomposition.eval_monicOf {d : ℕ} (a : Fin d → ℂ) (x : ℂ) : (monicOf a).eval x = x ^ d + ∑ i, a i * x ^ (i : ℕ) := by sorry
