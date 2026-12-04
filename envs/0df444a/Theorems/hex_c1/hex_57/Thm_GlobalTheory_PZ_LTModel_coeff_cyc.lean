-- Prove2me | Theorems.hex_c1.hex_57.Thm_GlobalTheory_PZ_LTModel_coeff_cyc
-- name    : GlobalTheory.PZ.LTModel.coeff_cyc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:24:59.574915+00:00
-- url     : https://prove2.me/theorems/c157e2c8-0634-59f1-9c57-badbc1ac1d80
-- title:
--   LTModel: coeff cyc
-- statement:
--   The LTModel construction uses the coeff cyc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LubinTateSeriesEqOfCoeffOneEq.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LubinTateSeriesEqOfCoeffOneEq.lean#L38-L41

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_ca.hex_be.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LubinTateSeriesEqOfCoeffOneEq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.PZ.LTModel.coeff_cyc (k : ℕ) (hk : k ≠ 0) (c : ℤ_[2]) :
    PowerSeries.coeff k (GlobalTheory.Cyc.cyc 2 ↥(OL Kb) c) = algebraMap ℤ_[2] ↥(OL Kb) (Ring.choose c k) := by sorry
