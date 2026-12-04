-- Prove2me | Theorems.hex_95.hex_d0.Thm_GlobalTheory_Cyc_Completion_actEE_toEE
-- name    : GlobalTheory.Cyc.Completion.actEE_toEE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:09:56.137433+00:00
-- url     : https://prove2.me/theorems/95d0a760-7ce9-52b7-aec9-754c65a69cdb
-- title:
--   Completion: act EE to EE
-- statement:
--   The Completion construction uses the act EE to EE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemEurOfTeichmullerSeries.lean#L220-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemEurOfTeichmullerSeries.lean#L220-L221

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
variable (O : Type) [CommRing O] [Algebra ℤ_[l] O]
open GlobalTheory.Cyc.Completion
open Series
variable (n : ℕ)
variable {l O n}
variable (l O n)

theorem GlobalTheory.Cyc.Completion.actEE_toEE (c : ℤ_[l]ˣ) (a : LetA O n) :
    actEE l O n c (toEE l O n a) = toEE l O n (letγ (act l O c) a) := by sorry
