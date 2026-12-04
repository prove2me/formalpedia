-- Prove2me | Theorems.hex_d0.hex_ae.Thm_GlobalTheory_Cyc_map_mem_E0
-- name    : GlobalTheory.Cyc.map_mem_E0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:08:57.636962+00:00
-- url     : https://prove2.me/theorems/d0ae7079-1cc7-553b-a595-fa11f48360cb
-- title:
--   Cyc: map mem E0
-- statement:
--   The Cyc construction uses the map mem E0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemEurOfTeichmullerSeries.lean#L402-L413
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemEurOfTeichmullerSeries.lean#L402-L413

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

theorem GlobalTheory.Cyc.map_mem_E0 (σ : WCb l →+* WCb l) (f : PowerSeries ℤ_[l] → PowerSeries ℤ_[l])
    (hσ : ∀ a, σ (inclW l (io a)) = inclW l (io (f a)))
    (hw : ∃ w ∈ E0 io, inclW l (io (f PowerSeries.X)) * w = 1) {x : WCb l} (hx : x ∈ E0 io) :
    σ x ∈ E0 io := by sorry
