-- Prove2me | Theorems.hex_79.hex_91.Thm_GlobalTheory_PZ_LTModel_IsLTEndo_unique
-- name    : GlobalTheory.PZ.LTModel.IsLTEndo_unique
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:27:17.105546+00:00
-- url     : https://prove2.me/theorems/79911314-ab59-5c50-87d2-9f2d2dcdb811
-- title:
--   LTModel: Is LTEndo unique
-- statement:
--   The LTModel construction uses the Is LTEndo unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LubinTateSeriesEqOfCoeffOneEq.lean#L238-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LubinTateSeriesEqOfCoeffOneEq.lean#L238-L240

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_ca.hex_be.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LubinTateSeriesEqOfCoeffOneEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Filter Topology
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.LTModel
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.PZ.LTModel.IsLTEndo_unique {K : FinExt l} {π a : ↥(OL K)} (hπ : Irreducible π) {φ ψ : PowerSeries ↥(OL K)}
    (h : IsLTEndo K π a φ) (h' : IsLTEndo K π a ψ) : φ = ψ := by sorry
