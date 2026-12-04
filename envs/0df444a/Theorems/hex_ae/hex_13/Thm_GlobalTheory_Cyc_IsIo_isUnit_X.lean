-- Prove2me | Theorems.hex_ae.hex_13.Thm_GlobalTheory_Cyc_IsIo_isUnit_X
-- name    : GlobalTheory.Cyc.IsIo.isUnit_X
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:08:57.844244+00:00
-- url     : https://prove2.me/theorems/ae13e249-7578-5754-8d1b-ff75af0526f1
-- title:
--   Is Io: is Unit X
-- statement:
--   The Is Io construction uses the is Unit X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemEurOfTeichmullerSeries.lean#L318-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemEurOfTeichmullerSeries.lean#L318-L326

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

theorem GlobalTheory.Cyc.IsIo.isUnit_X {e : OCb l} {io : PowerSeries ℤ_[l] →ₐ[ℤ_[l]] Ainf l} (h : IsIo e io) (he : e ≠ 1) :
    IsUnit (inclW l (io PowerSeries.X)) := by sorry
