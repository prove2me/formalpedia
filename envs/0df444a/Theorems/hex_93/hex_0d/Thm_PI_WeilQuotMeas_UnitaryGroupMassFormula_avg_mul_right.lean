-- Prove2me | Theorems.hex_93.hex_0d.Thm_PI_WeilQuotMeas_UnitaryGroupMassFormula_avg_mul_right
-- name    : PI.WeilQuotMeas.UnitaryGroupMassFormula.avg_mul_right
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T08:58:33.979271+00:00
-- url     : https://prove2.me/theorems/930dda26-b880-4ddd-ab12-8e00de86a676
-- title:
--   Unitary Group Mass Formula: avg mul right
-- statement:
--   The Unitary Group Mass Formula construction uses the avg mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeilQuotientMeasure/LintegralMulAvgComm.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeilQuotientMeasure/LintegralMulAvgComm.lean#L22-L25

import Mathlib
import Definitions.hex_fe.hex_2c.Def_Formalism_PeriodIntegrals_WeilQuotMeas
import Definitions.hex_a3.hex_30.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilQuotientMeasure_StepBruhat
import Definitions.hex_cc.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilQuotientMeasure_LintegralMulAvgComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Topology
open scoped ENNReal Pointwise
open PI PI.WeilQuotMeas PI.WeilQuotMeas.UnitaryGroupMassFormula
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {H : Subgroup G}

theorem PI.WeilQuotMeas.UnitaryGroupMassFormula.avg_mul_right (ν : Measure H) [ν.IsMulLeftInvariant] (f : G → ℝ≥0∞) (g : G) (k : H) :
    ∫⁻ h, f (g * (k : G) * (h : G)) ∂ν = ∫⁻ h, f (g * (h : G)) ∂ν := by sorry
