-- Prove2me | Theorems.hex_86.hex_f1.Thm_Noba2021_Bridges_firstMarkCoordinateValueOnSplitPath
-- name    : Noba2021.Bridges.firstMarkCoordinateValueOnSplitPath
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:34:12.292029+00:00
-- url     : https://prove2.me/theorems/86f14c5b-db48-5577-815a-99856de4f854
-- title:
--   First-mark occupation weight on the split path
-- statement:
--   At a genuine first positive mark, rewrite the pre-mark exits by those of the negative core and evaluate continuation at the core plus its mark.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_5d.hex_ff.Thm_Noba2021_Bridges_twoSidedExitBeforeCutoffAgrees
import Theorems.hex_fc.hex_66.Thm_Noba2021_Bridges_firstPositiveJumpClockOfCoreAndMarks
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.firstMarkCoordinateValueOnSplitPath (Y J : ℝ≥0 → ℝ) (s : ℝ≥0) (hs : 0 < s) (hY : IsCadlag Y)
    (hZ : IsCadlag (fun t => Y t+J t)) (hZ₀ : Y 0+J 0=0)
    (hBefore : ∀ t < s,J t=0) (hMark : 0 < J s)
    (hNo : ∀ t l : ℝ, 0 < t →
      Tendsto (fun u : ℝ => if u < 0 then 0 else Y u.toNNReal) (𝓝[<] t) (𝓝 l) →
        Y t.toNNReal ≤ l)
    (hAt : Tendsto (fun u : ℝ => if u < 0 then 0 else Y u.toNNReal) (𝓝[<] (s:ℝ)) (𝓝 (Y s)))
    (q a x : ℝ) (i : Bool) (p : ℝ → ℝ) (G : (ℝ≥0 → ℝ) → WithTop ℝ≥0)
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
        (if τ ≤ min u d then disc q τ else 0)*p (x+y (τ.untopD 0))) :
    let u := firstAbove (fun t (_ : Unit) => x+Y t) a ()
    let d := firstBelow (fun t (_ : Unit) => x+Y t) 0 ()
    let K := if i then (if u < d then disc q u else 0)
             else (if d < u then disc q d else 0)
    V (fun t => Y t+J t) =
      (if min u d < (s:WithTop ℝ≥0) then K else 0)+
      (if (s:WithTop ℝ≥0) ≤ min u d then disc q (s:WithTop ℝ≥0)*p (x+Y s+J s) else 0) := by sorry
