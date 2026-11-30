-- Prove2me | Theorems.hex_ce.hex_11.Thm_GlobalTheory_CellDens_DNorm_conj_apply
-- name    : GlobalTheory.CellDens.DNorm.conj_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:18:42.35986+00:00
-- url     : https://prove2.me/theorems/ce11d50f-d896-5a84-ac90-8c6216cc2d16
-- title:
--   DNorm: conj apply
-- statement:
--   The DNorm construction uses the conj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BigCellChartDifferentialSkewAndFrobenius.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BigCellChartDifferentialSkewAndFrobenius.lean#L72-L74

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

theorem GlobalTheory.CellDens.DNorm.conj_apply (M : Mat k r) (i j : Fin (2 * r + k + 1)) :
    (wC k r * M * wC k r) i j = M (sw k r i) (sw k r j) := by sorry
