-- Prove2me | Theorems.hex_b0.hex_58.Thm_Mata2024_Bridges_barrierSmoothedGridCashCorrectionLimitFromUnitMoment
-- name    : Mata2024.Bridges.barrierSmoothedGridCashCorrectionLimitFromUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:46:00.741959+00:00
-- url     : https://prove2.me/theorems/b058cf01-013d-523d-9702-0df6aaa36d4a
-- title:
--   BarrierSmoothedGridCashCorrectionLimitFromUnitMoment
-- statement:
--   Exact Lean-checked bridge used in barrier verification.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

theorem Mata2024.Bridges.barrierSmoothedGridCashCorrectionLimitFromUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Integrable (M.X 1) P)
    (q x β : ℝ) (hq : 0 ≤ q) (hβ : 1≤β) (π : Policy Ω) (hπ : Admissible M q x π)
    (b a : ℝ) (hab : a<b) (T : ℝ≥0) (hT : 0<T)
    (w d : ℝ → ℝ) (hw : Slopes w β) (hLip : LipschitzWith ⟨β,zero_le_one.trans hβ⟩ w)
    (hd : Continuous d) (hWD : ∀ t, HasDerivAt w (d t) t)
    (hAff : ∀ z ≥ a,w z=w a+(z-a))
    (Y : Ω×ℝ → ℝ) (A B : Ω → StieltjesFunction ℝ)
    (hPath : ∀ᵐ ω ∂P,
      (∀ t : ℝ≥0, A ω t=π.L t ω ∧ B ω t=π.R t ω ∧ Y (ω,(t:ℝ))=reserve M x π t ω) ∧
      (A ω).measure=pathMeasure (fun t => π.L t ω) ∧
      (B ω).measure=pathMeasure (fun t => π.R t ω) ∧
      (A ω).measure ⟂ₘ (B ω).measure ∧
      (∀ᵐ s ∂(A ω).measure,Y (ω,s)=b) ∧
      (∀ᵐ s ∂(B ω).measure,Y (ω,s)=0) ∧
      ∀ t, ContinuousWithinAt (fun s => Y (ω,s)) (Ici t) t) :
    let j (ω : Ω) (s : ℝ) := B ω s-Function.leftLim (B ω) s
    let K (ω : Ω) (s : ℝ) :=
      Real.exp (-q*s)*((if j ω s=0 then d 0 else (w 0-w (-j ω s))/j ω s)-β)
    let δ (n : ℕ) := T/((n:ℝ≥0)+1)
    let t (n i : ℕ) := (i:ℝ≥0)*δ n
    let y (n i : ℕ) (ω : Ω) := reserve M x π (t n (i+1)) ω
    let l (n i : ℕ) (ω : Ω) := π.L (t n (i+1)) ω-π.L (t n i) ω
    let r (n i : ℕ) (ω : Ω) := π.R (t n (i+1)) ω-π.R (t n i) ω
    AEStronglyMeasurable (fun ω => ∫ s in Ioc (0:ℝ) (T:ℝ),K ω s ∂(B ω).measure) P ∧
    Tendsto (fun n => ∑ i ∈ Finset.range (n+1), Real.exp (-q*(t n (i+1):ℝ)) *
      ∫ ω,w (y n i ω)-w (y n i ω+l n i ω-r n i ω)+l n i ω-β*r n i ω ∂P)
      atTop (𝓝 (∫ ω, ∫ s in Ioc (0:ℝ) (T:ℝ),K ω s ∂(B ω).measure ∂P)) := by sorry
