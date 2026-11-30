-- Prove2me | Theorems.hex_d0.hex_9c.Thm_GlobalTheory_CellDens_DNorm_norm_um
-- name    : GlobalTheory.CellDens.DNorm.norm_um
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:41:17.234143+00:00
-- url     : https://prove2.me/theorems/d09c79ff-1e0a-5451-a664-796acf5195b5
-- title:
--   DNorm: norm um
-- statement:
--   The DNorm construction uses the norm um property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BigCellChartDifferentialSkewAndFrobenius.lean#L140-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BigCellChartDifferentialSkewAndFrobenius.lean#L140-L142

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

theorem GlobalTheory.CellDens.DNorm.norm_um {m : ℕ} {S : Set (Matrix (Fin m) (Fin m) ℂ)} (X : lieE S) :
    ∑ i, ∑ j, ‖um X i j‖ ^ 2 = ‖X‖ ^ 2 := by sorry
