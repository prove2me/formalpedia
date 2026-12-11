-- Prove2me | Theorems.hex_91.hex_74.Thm_Mata2024_Bridges_conditionedSwitchPolicyGeometry
-- name    : Mata2024.Bridges.conditionedSwitchPolicyGeometry
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:50:58.149923+00:00
-- url     : https://prove2.me/theorems/9174154f-d4ae-53ff-be40-9a75f43beacd
-- title:
--   Conditioned Switch Policy Geometry
-- statement:
--   Conditioned Switch Policy Geometry. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.conditionedSwitchPolicyGeometry {Ω E C U : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSpace C] [MeasurableSpace U] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i j : E) (μ : Measure C) (Y : Ω→C×U) (hmY : Measurable Y) (Ξ : Ω→U) (hmΞ : Measurable Ξ)
    (hLaw : ((S.Pmap i).restrict {ω | S.state 1 ω = j}).map Y = μ.prod ((S.Pmap j).map Ξ))
    (A B X : ℝ≥0→(C×U)→ℝ) (x : C→ℝ)
    (hmA : ∀ t, Measurable (A t)) (hmB : ∀ t, Measurable (B t))
    (hmX : ∀ t, Measurable (X t)) (hmx : Measurable x)
    (ha : ∀ c : C, Adapted (S.Fmap j) (fun t ω => A t (c,Ξ ω)))
    (hb : ∀ c : C, Adapted (S.Fmap j) (fun t ω => B t (c,Ξ ω)))
    (hX : ∀ᵐ ω ∂S.Pmap j, ∀ c t, X t (c,Ξ ω) = S.X t ω)
    (hCd : ∀ᵐ ω ∂S.Pmap j, ∀ t, ContinuousWithinAt (fun s => S.X s ω) (Ici t) t)
    (hGood : ∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j →
      Monotone (fun t=> A t (Y ω)) ∧ Monotone (fun t => B t (Y ω)) ∧
        0 ≤ A 0 (Y ω) ∧ 0 ≤ B 0 (Y ω) ∧
        ∀ t, 0 ≤ x (Y ω).1 + X t (Y ω)-A t (Y ω)+B t (Y ω)) :
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let N (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    let L (z : ℝ≥0×(C×U)) := limUnder atTop (fun n => A (d n (N n z.1)) z.2)
    let R (z : ℝ≥0×(C×U)) := limUnder atTop (fun n => B (d n (N n z.1)) z.2)
    let ρ (c : C) : Policy Ω := ⟨fun t ω => L (t,c,Ξ ω),fun t ω => R (t,c,Ξ ω)⟩
    ∀ᵐ c ∂μ, IsPolicy (P:=S.Pmap j) (F:=S.Fmap j) (ρ c) ∧
      ∀ᵐ ω ∂S.Pmap j, ∀ t, 0 ≤ switchReserve S (x c) (ρ c) t ω := by sorry
