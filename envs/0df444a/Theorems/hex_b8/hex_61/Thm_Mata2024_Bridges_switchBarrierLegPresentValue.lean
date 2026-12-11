-- Prove2me | Theorems.hex_b8.hex_61.Thm_Mata2024_Bridges_switchBarrierLegPresentValue
-- name    : Mata2024.Bridges.switchBarrierLegPresentValue
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:50:59.214322+00:00
-- url     : https://prove2.me/theorems/b861dfc7-8029-5301-bdc2-8e45a3d8df13
-- title:
--   Switch Barrier Leg Present Value
-- statement:
--   Switch Barrier Leg Present Value. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.switchBarrierLegPresentValue {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (x : ℝ) (b : E → ℝ) (hb : Barriers S b)
    (π : Policy Ω) (hπ : IsSwitchBarrier S i b x π) :
    ∀ᵐ ω ∂S.Pmap i,
      let J (n : ℕ) := S.state n ω
      let W (n : ℕ) := S.driver (n,J n) ω
      let T (n : ℕ) := S.hold n ω
      let y (n : ℕ) (z : ℝ) (s : ℝ) := if s < 0 then 0 else z+W n s.toNNReal
      let CL (n : ℕ) (z : ℝ) (s : ℝ≥0) := if 0 < b (J n) then Lst (y n z) (b (J n)) (s : ℝ)
        else (variationOnFromTo (W n) univ 0 s+W n s)/2+max z 0
      let CR (n : ℕ) (z : ℝ) (s : ℝ≥0) := if 0 < b (J n) then Rst (y n z) (b (J n)) (s : ℝ)
        else (variationOnFromTo (W n) univ 0 s-W n s)/2+max (-z) 0
      let l (n : ℕ) (z : ℝ) := leftLim (fun s : ℝ => CL n z s.toNNReal) (T n : ℝ)
      let r (n : ℕ) (z : ℝ) := leftLim (fun s : ℝ => CR n z s.toNNReal) (T n : ℝ)
      let z : ℕ → ℝ := Nat.rec x (fun n y => y+W n (T n)+S.mark (n,J n,J (n+1)) ω-l n y+r n y)
      let D (n : ℕ) := ENNReal.ofReal (Real.exp (-(∑ k ∈ Finset.range n,S.q (J k)*(T k:ℝ))))
      let leg (n : ℕ) (A : ℝ≥0 → ℝ) :=
        ∫⁻ s in Ico (0:ℝ) (T n:ℝ),ENNReal.ofReal (Real.exp (-S.q (J n)*s)) ∂pathMeasure A
      (∫⁻ t, ENNReal.ofReal (discount S t.toNNReal ω) ∂pathMeasure (fun u => π.L u ω)) =
        (∑' n,D n*leg n (CL n (z n))) ∧
      (∫⁻ t, ENNReal.ofReal (discount S t.toNNReal ω) ∂pathMeasure (fun u => π.R u ω)) =
        (∑' n,D n*leg n (CR n (z n))) := by sorry
