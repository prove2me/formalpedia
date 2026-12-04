-- Prove2me | Theorems.hex_bc.hex_fe.Thm_GlobalTheory_Cyc_map_mem_E0_phi
-- name    : GlobalTheory.Cyc.map_mem_E0_phi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:10:03.699817+00:00
-- url     : https://prove2.me/theorems/bcfeb37e-54c1-54f3-bef9-f32c3cd855bc
-- title:
--   Cyc: map mem E0 phi
-- statement:
--   The Cyc construction uses the map mem E0 phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemEurOfTeichmullerSeries.lean#L425-L442
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemEurOfTeichmullerSeries.lean#L425-L442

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
variable (io : PowerSeries ℤ_[l] →ₐ[ℤ_[l]] Ainf l)
variable {io}

theorem GlobalTheory.Cyc.map_mem_E0_phi (hX : IsUnit (inclW l (io PowerSeries.X))) (σ : WCb l →+* WCb l)
    (hσ : ∀ a, σ (inclW l (io a)) = inclW l (io (phi l ℤ_[l] a))) {x : WCb l} (hx : x ∈ E0 io) :
    σ x ∈ E0 io := by sorry
