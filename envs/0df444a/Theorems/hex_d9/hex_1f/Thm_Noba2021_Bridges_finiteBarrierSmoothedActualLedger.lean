-- Prove2me | Theorems.hex_d9.hex_1f.Thm_Noba2021_Bridges_finiteBarrierSmoothedActualLedger
-- name    : Noba2021.Bridges.finiteBarrierSmoothedActualLedger
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T20:37:40.639764+00:00
-- url     : https://prove2.me/theorems/d91f70fc-bef0-585e-9b9b-92d428b67574
-- title:
--   Finite-horizon generator ledger for actual smoothed barrier paths
-- statement:
--   Combines exact native-style mesh estimates, cash chord convergence, and the original reserve path version.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.finiteBarrierSmoothedActualLedger {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (q x β : ℝ) (hq : 0<q) (hβ : 1≤β) (π : Policy Ω) (hπ : Admissible M q x π)
    (b T : ℝ≥0) (hT : 0<T)
    (hA : ∀ᵐ ω ∂P, ∀ t, reserve M x π t ω∈Icc 0 (b:ℝ))
    (w : ℝ → ℝ) (hw : Slopes w β) (hLip : LipschitzWith ⟨β,zero_le_one.trans hβ⟩ w)
    (hD : ContDiff ℝ 3 w) (a : ℝ) (hab : a<(b:ℝ)) (hAff : ∀ z ≥ a,w z=w a+(z-a))
    (B₂ B₃ : ℝ) (h₂ : 0 ≤ B₂) (h₃ : 0 ≤ B₃)
    (hb₂ : ∀ t, |iteratedDeriv 2 w t| ≤ B₂) (hb₃ : ∀ t, |iteratedDeriv 3 w t| ≤ B₃)
    (Y : Ω×ℝ → ℝ) (A B : Ω → StieltjesFunction ℝ)
    (hPath : ∀ᵐ ω ∂P,
      (∀ t : ℝ≥0, A ω t=π.L t ω ∧ B ω t=π.R t ω ∧ Y (ω,(t:ℝ))=reserve M x π t ω) ∧
      (A ω).measure=pathMeasure (fun t => π.L t ω) ∧
      (B ω).measure=pathMeasure (fun t => π.R t ω) ∧
      (A ω).measure ⟂ₘ (B ω).measure ∧
      (∀ᵐ s ∂(A ω).measure,Y (ω,s)=(b:ℝ)) ∧
      (∀ᵐ s ∂(B ω).measure,Y (ω,s)=0) ∧
      (∀ t, ContinuousWithinAt (fun s => Y (ω,s)) (Ici t) t) ∧
      (∀ t, ∃ l : ℝ,Tendsto (fun s => Y (ω,s)) (𝓝[<] t) (𝓝 l)) ∧
      π.L 0 ω=0 ∧ π.R 0 ω=0 ∧ Y (ω,0)=x) :
    let V (D : ℝ≥0 → Ω → ℝ) := (∫⁻ ω,
      ∫⁻ s in Icc (0:ℝ) (T:ℝ),ENNReal.ofReal (Real.exp (-q*s))
        ∂pathMeasure (fun u => D u ω) ∂P).toReal
    let j (ω : Ω) (s : ℝ) := B ω s-Function.leftLim (B ω) s
    let K (ω : Ω) (s : ℝ) :=
      Real.exp (-q*s)*((if j ω s=0 then deriv w 0 else (w 0-w (-j ω s))/j ω s)-β)
    let g (t : ℝ) := generator M w (deriv w) (iteratedDeriv 2 w) t-q*w t
    AEStronglyMeasurable (fun ω => ∫ s in Ioc (0:ℝ) (T:ℝ),K ω s ∂(B ω).measure) P ∧
    Real.exp (-q*(T:ℝ))*(∫ ω,w (Y (ω,(T:ℝ))) ∂P)-w x+V π.L-β*V π.R =
      (∫ ω, ∫ s in Ioc (0:ℝ) (T:ℝ),Real.exp (-q*s)*g (Y (ω,s)) ∂volume ∂P)+
      (∫ ω, ∫ s in Ioc (0:ℝ) (T:ℝ),K ω s ∂(B ω).measure ∂P) := by sorry
