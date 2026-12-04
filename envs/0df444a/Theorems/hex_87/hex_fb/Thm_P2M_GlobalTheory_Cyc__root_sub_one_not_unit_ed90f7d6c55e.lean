-- Prove2me | Theorems.hex_87.hex_fb.Thm_P2M_GlobalTheory_Cyc__root_sub_one_not_unit_ed90f7d6c55e
-- name    : P2M_GlobalTheory_Cyc__root_sub_one_not_unit_ed90f7d6c55e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:09:44.77491+00:00
-- url     : https://prove2.me/theorems/87fbe6a7-2c55-5855-94e1-7d8a27e27151
-- title:
--   P2 M Global Theory Cyc  root sub one not unit ed90f7d6c55e: P2 M Global Theory Cyc  root sub one not unit ed90f7d6c55e
-- statement:
--   The P2 M Global Theory Cyc  root sub one not unit ed90f7d6c55e construction uses the P2 M Global Theory Cyc  root sub one not unit ed90f7d6c55e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemEurOfTeichmullerSeries.lean#L338-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemEurOfTeichmullerSeries.lean#L338-L343

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_1c.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CyclotomicFrobeniusPowerSeriesXEqMulQuotient
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
open GlobalTheory GlobalTheory.Cyc
variable (l : ℕ) [Fact l.Prime]
open Series Completion
variable {l}

theorem P2M_GlobalTheory_Cyc__root_sub_one_not_unit_ed90f7d6c55e {P : LocPrime l} (AI : LocAinf l P) (s : ℕ) : ¬ IsUnit (AI.εroot s - 1) := by sorry

alias «GlobalTheory».«Cyc».«εroot_sub_one_not_unit» := P2M_GlobalTheory_Cyc__root_sub_one_not_unit_ed90f7d6c55e
