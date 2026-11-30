-- Prove2me | Theorems.hex_62.hex_a0.Thm_FD1D_stationary_expected_actualConfigurationCost_le_six
-- name    : FD1D.stationary_expected_actualConfigurationCost_le_six
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:46:54.59657+00:00
-- url     : https://prove2.me/theorems/62a0a3c0-d049-5612-83fa-e6639a6a7225
-- title:
--   FD1 D: stationary expected actual Configuration Cost le six
-- statement:
--   The stationary `6a/m` result transferred from a finite count law to an
--   arbitrary random law of actual spatial configurations.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/MeasureBridge.lean#L271-L340
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/MeasureBridge.lean#L271-L340

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_1c.hex_53.Def_FD1D_Realization
import Definitions.hex_3f.hex_88.Def_FD1D_MeasureBridge
set_option autoImplicit true
open FD1D
noncomputable section
open MeasureTheory
open ProbabilityTheory
open scoped BigOperators ENNReal

theorem FD1D.stationary_expected_actualConfigurationCost_le_six
    {m : ℕ} (hm : 1 ≤ m)
    {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace
      (InventoryState (DyadicNode (treeDepth m)) m)]
    [MeasurableSingletonClass
      (InventoryState (DyadicNode (treeDepth m)) m)]
    (P : Measure Ω)
    (μ : FiniteLaw
      (InventoryState (DyadicNode (treeDepth m)) m))
    (C : Ω → SupplyConfiguration (treeDepth m) m)
    (hstate : AEMeasurable (fun ω => (C ω).countState) P)
    (hcost : Integrable (fun ω =>
      HierarchicalDynamics.actualConfigurationCost
        (parameterA m : ℝ) (by omega) (C ω)) P)
    (hmap :
      Measure.map (fun ω => (C ω).countState) P = μ.toMeasure)
    (hμ : (parameterizedKernel m hm).IsStationary μ) :
    ∫ ω,
        HierarchicalDynamics.actualConfigurationCost
          (parameterA m : ℝ) (by omega) (C ω) ∂P ≤
      6 * (parameterA m : ℝ) / (m : ℝ) := by sorry
