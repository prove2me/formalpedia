-- Prove2me | Theorems.hex_c1.hex_33.Thm_GlobalTheory_CellDens_DNorm_skew_conj
-- name    : GlobalTheory.CellDens.DNorm.skew_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:41:17.119137+00:00
-- url     : https://prove2.me/theorems/c133e909-38ef-52ce-a41f-bc6929f89d8d
-- title:
--   DNorm: skew conj
-- statement:
--   The DNorm construction uses the skew conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BigCellChartDifferentialSkewAndFrobenius.lean#L96-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BigCellChartDifferentialSkewAndFrobenius.lean#L96-L102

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

theorem GlobalTheory.CellDens.DNorm.skew_conj {M : Mat k r} (h : Mᴴ * Hpk k r + Hpk k r * M = 0) :
    (wC k r * M * wC k r)ᴴ * Hpk k r + Hpk k r * (wC k r * M * wC k r) = 0 := by sorry
