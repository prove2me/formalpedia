-- Prove2me | Theorems.hex_6c.hex_e6.Thm_GlobalTheory_PadicLogUnits_norm_sub_one
-- name    : GlobalTheory.PadicLogUnits.norm_sub_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:01:32.865308+00:00
-- url     : https://prove2.me/theorems/6ce6510b-b9e7-442d-b9d0-f3259a15ecf6
-- title:
--   Padic Log Units: norm sub one
-- statement:
--   The Padic Log Units construction uses the norm sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormUnitPowSubOne.lean#L185-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormUnitPowSubOne.lean#L185-L189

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

theorem GlobalTheory.PadicLogUnits.norm_sub_one : ‖(l : ℚ_[l]) - 1‖ = 1 := by sorry
