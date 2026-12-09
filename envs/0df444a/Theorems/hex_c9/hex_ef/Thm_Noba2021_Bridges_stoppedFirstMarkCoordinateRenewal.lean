-- Prove2me | Theorems.hex_c9.hex_ef.Thm_Noba2021_Bridges_stoppedFirstMarkCoordinateRenewal
-- name    : Noba2021.Bridges.stoppedFirstMarkCoordinateRenewal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T20:57:02.186255+00:00
-- url     : https://prove2.me/theorems/c9ef7da1-a212-59eb-9869-e15d9dd84704
-- title:
--   Measurable first-mark renewal value
-- statement:
--   The actual exit reward equals a measurable path expectation formed from the pre-mark reward and the strong-Markov continuation at the stopped reserve.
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
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.stoppedFirstMarkCoordinateRenewal {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a x : ℝ) (hq : 0 < q) (i : Bool)
    (p : ℝ → ℝ) (hp : Measurable p) (hpb : ∀ z,p z∈Icc (0:ℝ) 1)
    (he : p = if i then phiUp M q a else phiDown M q a) :
    ∃ G : (ℝ≥0 → ℝ) → WithTop ℝ≥0, Measurable G ∧
      (∀ y : ℝ≥0 → ℝ, IsCadlag y → y 0=0 →
        let Y (x : ℝ) := if x<0 then 0 else y x.toNNReal
        (G y : ℝ≥0∞)=sInf ((fun s : ℝ => (s.toNNReal:ℝ≥0∞)) ''
          {s : ℝ | 0 < s ∧ Function.leftLim Y s < Y s})) ∧
      ∃ V : (ℝ≥0 → ℝ) → ℝ, Measurable V ∧
        p x=(∫ ω,V (fun t => M.X t ω) ∂P) ∧
        ∀ y : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt y (Ici t) t) →
          let u := firstAbove (fun t (_ : Unit) => x+y t) a ()
          let d := firstBelow (fun t (_ : Unit) => x+y t) 0 ()
          let τ := G y
          let K := if i then (if u < d then disc q u else 0)
                   else (if d < u then disc q d else 0)
          V y = (if min u d < τ then K else 0)+
            (if τ ≤ min u d then disc q τ else 0)*p (x+y (τ.untopD 0)) := by sorry
