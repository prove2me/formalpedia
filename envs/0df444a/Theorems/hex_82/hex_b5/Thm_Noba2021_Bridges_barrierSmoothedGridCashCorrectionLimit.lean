-- Prove2me | Theorems.hex_82.hex_b5.Thm_Noba2021_Bridges_barrierSmoothedGridCashCorrectionLimit
-- name    : Noba2021.Bridges.barrierSmoothedGridCashCorrectionLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T20:37:41.088486+00:00
-- url     : https://prove2.me/theorems/82b56bb6-fa30-560c-a0f5-1846439ae10e
-- title:
--   Exact grid cash correction converges to the injection-only Stieltjes boundary correction
-- statement:
--   Dividend corrections vanish by affine upper continuation; the lower correction is the smooth derivative or jump secant under the actual injection measure.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

theorem Noba2021.Bridges.barrierSmoothedGridCashCorrectionLimit {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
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
