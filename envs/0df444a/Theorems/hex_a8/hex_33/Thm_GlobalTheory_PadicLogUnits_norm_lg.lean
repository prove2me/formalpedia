-- Prove2me | Theorems.hex_a8.hex_33.Thm_GlobalTheory_PadicLogUnits_norm_lg
-- name    : GlobalTheory.PadicLogUnits.norm_lg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:03:30.54005+00:00
-- url     : https://prove2.me/theorems/a8333fd9-6063-4568-aab0-cc9cba414c55
-- title:
--   Padic Log Units: norm lg
-- statement:
--   The Padic Log Units construction uses the norm lg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormUnitPowSubOne.lean#L45-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormUnitPowSubOne.lean#L45-L57

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_89.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUnitPowSubOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open GlobalTheory GlobalTheory.PadicLogUnits
variable {l : ℕ} [hl : Fact l.Prime]

theorem GlobalTheory.PadicLogUnits.norm_lg {x : ℚ_[l]} (hx : ‖x - 1‖ ≤ 1 / 3) : ‖lg x‖ = ‖x - 1‖ := by sorry
