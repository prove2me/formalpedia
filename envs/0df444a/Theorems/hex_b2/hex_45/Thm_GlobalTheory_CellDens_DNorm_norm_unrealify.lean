-- Prove2me | Theorems.hex_b2.hex_45.Thm_GlobalTheory_CellDens_DNorm_norm_unrealify
-- name    : GlobalTheory.CellDens.DNorm.norm_unrealify
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:41:16.810856+00:00
-- url     : https://prove2.me/theorems/b245f3c1-b8a8-5e6e-9af0-c6558abced85
-- title:
--   DNorm: norm unrealify
-- statement:
--   The DNorm construction uses the norm unrealify property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BigCellChartDifferentialSkewAndFrobenius.lean#L130-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BigCellChartDifferentialSkewAndFrobenius.lean#L130-L138

import Mathlib
import Definitions.hex_13.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Dchart
import Definitions.hex_c2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieAlgebraBesselModelMiddleUnitaryEntries
import Definitions.hex_ad.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieEntriesUnipotentBesselNCharacterizationStatement
import Definitions.hex_1b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BigCellChartDifferentialSkewAndFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.CellDens
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CellDens GlobalTheory.CellDens.DNorm
variable {k r : ℕ}

theorem GlobalTheory.CellDens.DNorm.norm_unrealify {m : ℕ} (x : EuclideanSpace ℝ (Fin m × Fin m × Bool)) :
    ∑ i, ∑ j, ‖unrealify x i j‖ ^ 2 = ‖x‖ ^ 2 := by sorry
