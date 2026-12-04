-- Prove2me | Theorems.hex_6d.hex_74.Thm_P2M_GlobalTheory_Cyc__root_ne_one_939f020ee850
-- name    : P2M_GlobalTheory_Cyc__root_ne_one_939f020ee850
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:08:19.127087+00:00
-- url     : https://prove2.me/theorems/6d746ded-2222-5435-ad68-dbd3c4ae104e
-- title:
--   P2 M Global Theory Cyc  root ne one 939f020ee850: P2 M Global Theory Cyc  root ne one 939f020ee850
-- statement:
--   The P2 M Global Theory Cyc  root ne one 939f020ee850 construction uses the P2 M Global Theory Cyc  root ne one 939f020ee850 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemEurOfTeichmullerSeries.lean#L335-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemEurOfTeichmullerSeries.lean#L335-L336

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

theorem P2M_GlobalTheory_Cyc__root_ne_one_939f020ee850 {P : LocPrime l} (AI : LocAinf l P) (s : ℕ) : AI.εroot s ≠ 1 := by sorry

alias «GlobalTheory».«Cyc».«εroot_ne_one» := P2M_GlobalTheory_Cyc__root_ne_one_939f020ee850
