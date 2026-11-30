-- Prove2me | Theorems.hex_ab.hex_5d.Thm_GlobalTheory_PadicLogUnits_lg_pow
-- name    : GlobalTheory.PadicLogUnits.lg_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:46:20.680016+00:00
-- url     : https://prove2.me/theorems/ab5d816b-8dcc-4461-afdb-5231688686ce
-- title:
--   Padic Log Units: lg pow
-- statement:
--   The Padic Log Units construction uses the lg pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormUnitPowSubOne.lean#L133-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormUnitPowSubOne.lean#L133-L142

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

theorem GlobalTheory.PadicLogUnits.lg_pow {x : ℚ_[l]} (hx : ‖x - 1‖ ≤ 1 / 3) (m : ℕ) :
    ‖x ^ m - 1‖ ≤ 1 / 3 ∧ lg (x ^ m) = m * lg x := by sorry
