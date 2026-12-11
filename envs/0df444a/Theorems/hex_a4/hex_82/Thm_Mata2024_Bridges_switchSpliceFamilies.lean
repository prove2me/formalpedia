-- Prove2me | Theorems.hex_a4.hex_82.Thm_Mata2024_Bridges_switchSpliceFamilies
-- name    : Mata2024.Bridges.switchSpliceFamilies
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:50:58.872348+00:00
-- url     : https://prove2.me/theorems/a4824cde-2a54-506b-a9e0-f07c1cee2df3
-- title:
--   Switch Splice Families
-- statement:
--   Switch Splice Families. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.switchSpliceFamilies {Ω E U : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSpace U] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (x : ℝ) (V : E→ℝ≥0×U→ℝ×E) (hmV : ∀ j, Measurable (V j)) (Ξ : Ω→U) (hmΞ : Measurable Ξ)
    (hShift : ∀ j, ∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j → ∀ t,
      V j (t,Ξ ω) = (S.X (S.hold 0 ω+t) ω-S.X (S.hold 0 ω) ω,S.H (S.hold 0 ω+t) ω))
    (L R : ℝ≥0×(ℝ≥0→ℝ)→ℝ) (O P : ℝ≥0→Ω→ℝ)
    (hmO : Adapted (S.Fmap i) O) (hmP : Adapted (S.Fmap i) P)
    (hOP : ∀ᵐ ω ∂S.Pmap i, ∀ t < S.hold 0 ω,
      O t ω = L (t,S.driver (0,i) ω) ∧ P t ω = R (t,S.driver (0,i) ω))
    (hFirst : ∀ᵐ ω ∂S.Pmap i,
      let L' (t : ℝ≥0) := L (t,S.driver (0,i) ω)
      let R' (t : ℝ≥0) := R (t,S.driver (0,i) ω)
      Monotone L' ∧ Monotone R' ∧ 0 ≤ L' 0 ∧ 0 ≤ R' 0 ∧
        (∀ t, ContinuousWithinAt L' (Ici t) t) ∧ (∀ t, ContinuousWithinAt R' (Ici t) t) ∧
        ∀ t, 0 ≤ x+S.driver (0,i) ω t-L' t+R' t)
    (G H : E→ℕ→(t : ℝ≥0)→(Iic t→ℝ×E)→ℝ)
    (hmG : ∀ j n t, Measurable (G j n t)) (hmH : ∀ j n t, Measurable (H j n t))
    (A B : E→ℕ→ℝ≥0×U→ℝ)
    (K : E→ℝ→ℕ) (hmK : ∀ j, Measurable (K j))
    (z : E→ℕ→ℝ) (hmZ : ∀ j, Measurable (z j))
    (hZ : ∀ j w, w ≤ z j (K j w))
    (hTail : ∀ᵐ ω ∂S.Pmap i, ∀ n : ℕ,
      let j := S.state 1 ω
      let f (t : ℝ≥0) := A j n (t,Ξ ω)
      let g (t : ℝ≥0) := B j n (t,Ξ ω)
      Monotone f ∧ Monotone g ∧ 0 ≤ f 0 ∧ 0 ≤ g 0 ∧
        (∀ t, ContinuousWithinAt f (Ici t) t) ∧ (∀ t, ContinuousWithinAt g (Ici t) t) ∧
        ∀ t, 0 ≤ z j n+(V j (t,Ξ ω)).1-f t+g t) :
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C₀ (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    let l (ω : Ω) := leftLim (fun a : ℝ => L (a.toNNReal,S.driver (0,i) ω)) (S.hold 0 ω:ℝ)
    let r (ω : Ω) := leftLim (fun a : ℝ => R (a.toNNReal,S.driver (0,i) ω)) (S.hold 0 ω:ℝ)
    let y (ω : Ω) := x+S.X (S.hold 0 ω) ω-l ω+r ω
    (∀ j n t u, A j n (t,u) = limUnder atTop (fun m => G j n (d m (C₀ m t)) (fun s => V j (s.val,u)))) →
    (∀ j n t u, B j n (t,u) = limUnder atTop (fun m => H j n (d m (C₀ m t)) (fun s => V j (s.val,u)))) →
    Adapted (S.Fmap i) (fun t ω => if S.hold 0 ω ≤ t then (l ω,r ω,y ω,S.state 1 ω) else (0,0,0,i)) →
    ∃ π : Policy Ω, IsPolicy (P:=S.Pmap i) (F:=S.Fmap i) π ∧
      (∀ᵐ ω ∂S.Pmap i, ∀ t, 0 ≤ switchReserve S x π t ω) ∧
      (∀ᵐ ω ∂S.Pmap i, ∀ t < S.hold 0 ω,
        π.L t ω = L (t,S.driver (0,i) ω) ∧ π.R t ω = R (t,S.driver (0,i) ω)) ∧
      ∀ᵐ ω ∂S.Pmap i, ∀ t,
        let j := S.state 1 ω
        let n := K j (y ω)
        A j n (t,Ξ ω) = π.L (S.hold 0 ω+t) ω-leftLim (fun a : ℝ => π.L a.toNNReal ω) (S.hold 0 ω:ℝ) ∧
        B j n (t,Ξ ω)+ (z j n-y ω) =
          π.R (S.hold 0 ω+t) ω-leftLim (fun a : ℝ => π.R a.toNNReal ω) (S.hold 0 ω:ℝ) := by sorry
