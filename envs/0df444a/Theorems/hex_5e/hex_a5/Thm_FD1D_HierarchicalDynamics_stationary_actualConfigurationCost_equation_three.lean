-- Prove2me | Theorems.hex_5e.hex_a5.Thm_FD1D_HierarchicalDynamics_stationary_actualConfigurationCost_equation_three
-- name    : FD1D.HierarchicalDynamics.stationary_actualConfigurationCost_equation_three
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:46:47.812062+00:00
-- url     : https://prove2.me/theorems/5ea56f28-93a0-554c-bf7b-dc7cd944a471
-- title:
--   Hierarchical Dynamics: stationary actual Configuration Cost equation three
-- statement:
--   Stationary equation (3) for an arbitrary random spatial configuration.  Only
--   the count pushforward is required to be stationary; configurations in the
--   same count-state fiber may have any distribution.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/MeasureBridge.lean#L218-L263
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/MeasureBridge.lean#L218-L263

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

theorem FD1D.HierarchicalDynamics.stationary_actualConfigurationCost_equation_three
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
      Measure.map (fun ω => (C ω).countState) P = μ.toMeasure)
    (hμ : (kernel (L := L) (m := m) a ha hm).IsStationary μ) :
    ∫ ω, actualConfigurationCost a hm (C ω) ∂P ≤
      1 / ((2 ^ L : ℕ) : ℝ) +
        a / Real.sqrt 6 *
          Real.sqrt
            (μ.expect (fun x => stateHazardEnergy a x L) -
              1 / (m : ℝ) ^ 2) := by sorry
