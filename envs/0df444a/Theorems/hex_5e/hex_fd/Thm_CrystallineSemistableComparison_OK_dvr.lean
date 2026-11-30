-- Prove2me | Theorems.hex_5e.hex_fd.Thm_CrystallineSemistableComparison_OK_dvr
-- name    : CrystallineSemistableComparison.OK_dvr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:06:54.797135+00:00
-- url     : https://prove2.me/theorems/5efdbb4c-d92f-5125-bb97-2140c2a2a861
-- title:
--   Crystalline Semistable Comparison: OK dvr
-- statement:
--   The Crystalline Semistable Comparison construction uses the OK dvr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/NormLtOneOfIrreducible.lean#L104-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/NormLtOneOfIrreducible.lean#L104-L116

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
variable [FiniteDimensional ℚ_[l] K]

theorem CrystallineSemistableComparison.OK_dvr : IsDiscreteValuationRing (OK l K) := by sorry
