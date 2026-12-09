-- Prove2me | Theorems.hex_78.hex_d1.Thm_Noba2021_Bridges_firstMarkCoordinateExpectationOnProduct
-- name    : Noba2021.Bridges.firstMarkCoordinateExpectationOnProduct
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T21:14:03.426788+00:00
-- url     : https://prove2.me/theorems/78d14a97-b63f-5666-9dd6-be1959369627
-- title:
--   Independent first-mark product expectation
-- statement:
--   Transfer actual first-mark renewal value to exponential arrival and independent mark on the product law, keeping strict competing exits.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.firstMarkCoordinateExpectationOnProduct {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : Measure Ξ) [IsProbabilityMeasure R]
    (ρ μ : Measure ℝ) [IsProbabilityMeasure ρ] [NullSingletonClass ρ] [IsProbabilityMeasure μ]
    (Y : Ω → ℝ≥0 → ℝ) (J : Ξ → ℝ≥0 → ℝ) (T L : Ξ → ℝ)
    (hYm : Measurable Y) (hTm : AEMeasurable T R) (hLm : AEMeasurable L R)
    (hLaw : R.map (fun ω => (T ω,L ω))=ρ.prod μ)
    (hZ : ∀ᵐ w ∂P.prod R,
      let s := (T w.2).toNNReal
      IsCadlag (Y w.1) ∧ IsCadlag (fun t => Y w.1 t+J w.2 t) ∧
      Y w.1 0+J w.2 0=0 ∧ 0 < T w.2 ∧ L w.2=J w.2 s ∧ 0 < L w.2 ∧
      (∀ t < s,J w.2 t=0) ∧
      (∀ t l : ℝ, 0 < t →
        Tendsto (fun u : ℝ => if u < 0 then 0 else Y w.1 u.toNNReal) (𝓝[<] t) (𝓝 l) →
          Y w.1 t.toNNReal ≤ l) ∧
      Tendsto (fun u : ℝ => if u < 0 then 0 else Y w.1 u.toNNReal) (𝓝[<] (s:ℝ)) (𝓝 (Y w.1 s)))
    (q a x : ℝ) (hq : 0 < q) (i : Bool) (p : ℝ → ℝ) (hp : Measurable p)
    (G : (ℝ≥0 → ℝ) → WithTop ℝ≥0)
    (hG : ∀ y : ℝ≥0 → ℝ, IsCadlag y → y 0=0 →
      let P (x : ℝ) := if x < 0 then 0 else y x.toNNReal
      (G y : ℝ≥0∞)=sInf ((fun s : ℝ => (s.toNNReal:ℝ≥0∞)) ''
        {s : ℝ | 0 < s ∧ Function.leftLim P s < P s}))
    (V : (ℝ≥0 → ℝ) → ℝ)
    (hV : ∀ y : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt y (Ici t) t) →
      let u := firstAbove (fun t (_ : Unit) => x+y t) a ()
      let d := firstBelow (fun t (_ : Unit) => x+y t) 0 ()
      let τ := G y
      let K := if i then (if u < d then disc q u else 0)
               else (if d < u then disc q d else 0)
      V y = (if min u d < τ then K else 0)+
        (if τ ≤ min u d then disc q τ else 0)*p (x+y (τ.untopD 0)))
    (U D : Ω → WithTop ℝ≥0) (hU : Measurable U) (hD : Measurable D)
    (hUD : ∀ᵐ w ∂P, U w=firstAbove (fun t (_ : Unit) => x+Y w t) a () ∧
      D w=firstBelow (fun t (_ : Unit) => x+Y w t) 0 ())
    (E : (ℝ≥0 → ℝ)×ℝ≥0 → ℝ) (hEm : Measurable E)
    (hE : ∀ y : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt y (Ici t) t) → ∀ t,E (y,t)=y t) :
    let head (w : Ω) := if i then U w else D w
    let other (w : Ω) := if i then D w else U w
    let f (z : Ω×(ℝ×ℝ)) := if head z.1 < other z.1 ∧ head z.1≠⊤ ∧
        (↑((head z.1).untopD 0):ℝ) < z.2.1 then disc q (head z.1) else 0
    let K (z : Ω×(ℝ×ℝ)) := if 0 ≤ z.2.1 ∧
        (z.2.1.toNNReal:WithTop ℝ≥0) < min (U z.1) (D z.1)
      then Real.exp (-q*z.2.1)*p (x+E (Y z.1,z.2.1.toNNReal)+z.2.2) else 0
    (∫ w : Ω×Ξ,V (fun t => Y w.1 t+J w.2 t) ∂P.prod R) =
      ∫ z : Ω×(ℝ×ℝ),f z+K z ∂P.prod (ρ.prod μ) := by sorry
