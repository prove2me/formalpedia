-- Prove2me | Theorems.hex_b2.hex_ed.Thm_Mata2024_Bridges_switchFirstCashDPP
-- name    : Mata2024.Bridges.switchFirstCashDPP
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:50:58.340659+00:00
-- url     : https://prove2.me/theorems/b2edd89c-659b-5c1d-aca8-727d037f0aaa
-- title:
--   Switch First Cash DPP
-- statement:
--   Switch First Cash DPP. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3250000

theorem Mata2024.Bridges.switchFirstCashDPP {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (B : E → ℝ≥0×(ℝ×(ℝ≥0→ℝ)) → ℝ) (F : E → ℝ≥0×(ℝ×(ℝ≥0→ℝ)) → ℝ≥0∞)
    (hB : ∀ j, Measurable (B j)) (hF : ∀ j, Measurable (F j))
    (i : E) (x : ℝ) :
    let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
    let U := (ℕ→E×ℝ≥0)×(((ℕ×E)→(ℝ≥0→ℝ))×(A→ℝ))
    let state (i : E) (p : U) (n : ℕ) := if n = 0 then i else (p.1 (n-1)).1
    let hold (p : U) (n : ℕ) := (p.1 n).2
    let drv (i : E) (p : U) (n : ℕ) := p.2.1 (n,state i p n)
    let mark (i : E) (p : U) (n : ℕ) :=
      if h : state i p n ≠ state i p (n+1) then p.2.2 ⟨(n,state i p n,state i p (n+1)),h⟩ else 0
    let z (i : E) (x : ℝ) (p : U) : ℕ → ℝ := Nat.rec x (fun n y => B (state i p n) (hold p n,y,drv i p n)+mark i p n)
    let d (i : E) (p : U) (n : ℕ) := ENNReal.ofReal (Real.exp (-(∑ k ∈ Finset.range n,S.q (state i p k)*(hold p k:ℝ))))
    let cash (i : E) (x : ℝ) (p : U) := ∑' n,d i p n * F (state i p n) (hold p n,z i x p n,drv i p n)
    let Ξ (ω : Ω) : U :=
      (fun n => (S.state (n+1) ω,S.hold n ω),fun a => S.driver a ω,fun a => S.mark a.val ω)
    let Tlaw := (expMeasure (exitRate S i)).map Real.toNNReal
    let Dlaw := (S.Psingle i).map (fun ω t => (S.single i).X t ω)
    let μ (j : E) := ((ENNReal.ofReal (S.rate i j / exitRate S i)) • Tlaw).prod (Dlaw.prod (S.jumpLaw i j))
    let g (j : E) (u : ℝ) := ∫⁻ ω,cash j u (Ξ ω) ∂S.Pmap j
    let f (a : ℝ≥0×(ℝ≥0→ℝ)×ℝ) := F i (a.1,x,a.2.1)
    let w (a : ℝ≥0×(ℝ≥0→ℝ)×ℝ) := ENNReal.ofReal (Real.exp (-S.q i*(a.1:ℝ)))
    let y (a : ℝ≥0×(ℝ≥0→ℝ)×ℝ) := B i (a.1,x,a.2.1)+a.2.2
    (∫⁻ ω,cash i x (Ξ ω) ∂S.Pmap i) =
      ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        ((∫⁻ a,f a ∂μ j) + (∫⁻ a,w a*g j (y a) ∂μ j)) := by sorry
