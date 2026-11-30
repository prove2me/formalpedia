-- Prove2me | Theorems.hex_6d.hex_ae.Thm_CrystallineSemistableComparison_norm_lt_one_of_irreducible
-- name    : CrystallineSemistableComparison.norm_lt_one_of_irreducible
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:06:37.514075+00:00
-- url     : https://prove2.me/theorems/6daed290-3e10-5d71-8910-754f9b4140c5
-- title:
--   Crystalline Semistable Comparison: norm lt one of irreducible
-- statement:
--   The Crystalline Semistable Comparison construction uses the norm lt one of irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/NormLtOneOfIrreducible.lean#L59-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/NormLtOneOfIrreducible.lean#L59-L60

import Mathlib
import Definitions.hex_c8.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HarishChandraFormulaStatement
import Definitions.hex_68.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_NormLtOneOfIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem CrystallineSemistableComparison.norm_lt_one_of_irreducible {ϖ : OK l K} (h : Irreducible ϖ) : ‖((ϖ : K) : PadicAlgCl l)‖ < 1 := by sorry
