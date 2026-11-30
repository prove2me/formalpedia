-- Prove2me | Theorems.hex_c5.hex_37.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_eWeight_bounds_36460f4927c3
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_eWeight_bounds_36460f4927c3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:26:21.663949+00:00
-- url     : https://prove2.me/theorems/c5372b89-f2c8-577a-86d1-5afaae8d2cdd
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit e Weight bounds 36460f4927c3: P2 M Ground Theory Heights  Heights Analytic Limit e Weight bounds 36460f4927c3
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit e Weight bounds 36460f4927c3 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit e Weight bounds 36460f4927c3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLemmaEWeight.lean#L252-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLemmaEWeight.lean#L252-L265

import Mathlib
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_7c.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PChartLeviThGe
import Definitions.hex_e4.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaEWeight
import Definitions.hex_dd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaETailLog
import Definitions.hex_f3.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PKaehlerBound
import Definitions.hex_11.hex_c1.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLogNormHolo
import Definitions.hex_2b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_EnergyStep
import Definitions.hex_b0.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaEWeight
import Theorems.hex_2a.hex_5d.Thm_ReciprocityTheory_AnForm_A_le_tmax
import Theorems.hex_55.hex_16.Thm_ReciprocityTheory_AnForm_A_regMaxLevi_thm
import Theorems.hex_a4.hex_02.Thm_ReciprocityTheory_AnForm_A_regMax_thm
import Theorems.hex_cc.hex_c5.Thm_ReciprocityTheory_AnForm_A_tmax_le
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_d7.hex_53.Thm_ReciprocityTheory_AnForm_levi_re_analytic
import Theorems.hex_a3.hex_3c.Thm_ReciprocityTheory_AnForm_levi_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology
open scoped ContDiff
open ReciprocityTheory.AnForm (levi levi_congr levi_add_smul levi_re_analytic levi_zero)
open ReciprocityTheory.AnForm.A (regMax regMax_thm regMaxLevi_thm tmax le_tmax tmax_le)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection IsPsh logNormSec)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_eWeight_bounds_36460f4927c3 {L : LocPot X} {s : X → X → ℂ} (c₀ l : ℝ) {z : X} (hz : z ∈ secOpen s) :
    min (c₀ * rSec L s z) l ≤ -eWeight L s c₀ l z ∧ -eWeight L s c₀ l z ≤ c₀ * rSec L s z + 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«eWeight_bounds» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_eWeight_bounds_36460f4927c3
