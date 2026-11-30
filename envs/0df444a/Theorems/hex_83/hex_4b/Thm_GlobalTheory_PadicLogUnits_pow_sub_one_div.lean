-- Prove2me | Theorems.hex_83.hex_4b.Thm_GlobalTheory_PadicLogUnits_pow_sub_one_div
-- name    : GlobalTheory.PadicLogUnits.pow_sub_one_div
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:39:22.927862+00:00
-- url     : https://prove2.me/theorems/834b5e76-f16e-44a2-8df7-52965172502f
-- title:
--   Padic Log Units: pow sub one div
-- statement:
--   The Padic Log Units construction uses the pow sub one div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormUnitPowSubOne.lean#L83-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormUnitPowSubOne.lean#L83-L96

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

theorem GlobalTheory.PadicLogUnits.pow_sub_one_div (y : ℚ_[l]) (M : ℕ) :
    ((1 + y) ^ (M + 1) - 1) / ((M + 1 : ℕ) : ℚ_[l]) =
      ∑' k : ℕ, ((M.choose k : ℕ) : ℚ_[l]) * (y ^ (k + 1) / ((k : ℚ_[l]) + 1)) := by sorry
