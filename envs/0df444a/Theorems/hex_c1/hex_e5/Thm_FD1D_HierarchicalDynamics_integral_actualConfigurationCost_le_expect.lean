-- Prove2me | Theorems.hex_c1.hex_e5.Thm_FD1D_HierarchicalDynamics_integral_actualConfigurationCost_le_expect
-- name    : FD1D.HierarchicalDynamics.integral_actualConfigurationCost_le_expect
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:50:46.433158+00:00
-- url     : https://prove2.me/theorems/c1e58675-6dea-426f-8a3c-e2a5f527d02e
-- title:
--   Hierarchical Dynamics: integral actual Configuration Cost le expect
-- statement:
--   An arbitrary spatial law is bounded by the finite-law expectation of the
--   canonical Haar pointwise majorant whenever its count-state pushforward is the
--   given finite law.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/MeasureBridge.lean#L179-L211
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/MeasureBridge.lean#L179-L211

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
open FD1D.HierarchicalDynamics
variable {L m : ℕ}

theorem FD1D.HierarchicalDynamics.integral_actualConfigurationCost_le_expect
    {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace (InventoryState (DyadicNode L) m)]
    [MeasurableSingletonClass (InventoryState (DyadicNode L) m)]
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (P : Measure Ω)
    (μ : FiniteLaw (InventoryState (DyadicNode L) m))
    (C : Ω → SupplyConfiguration L m)
    (hstate : AEMeasurable (fun ω => (C ω).countState) P)
    (hcost : Integrable (fun ω => actualConfigurationCost a hm (C ω)) P)
    (hmap :
      Measure.map (fun ω => (C ω).countState) P = μ.toMeasure) :
    ∫ ω, actualConfigurationCost a hm (C ω) ∂P ≤
      μ.expect (fun x =>
        1 / ((2 ^ L : ℕ) : ℝ) +
          cdfTransportArea
            (haarCombination (haarNodeLeft (L := L))
              (haarNodeWidth (L := L))
              (stateHaarCoefficient a x))) := by sorry
