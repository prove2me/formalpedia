-- Prove2me | Theorems.hex_4e.hex_c6.Thm_Noba2021_Bridges_lowerLegActualComplete
-- name    : Noba2021.Bridges.lowerLegActualComplete
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:07:16.270669+00:00
-- url     : https://prove2.me/theorems/4ec60080-6deb-592c-b288-e1b5573b90b7
-- title:
--   Full chronological lower episode of the actual reflected reserve
-- statement:
--   Invert the reserve and swap regulators. No dividends accrue before the next upper crossing, whose atom has no injection and lands exactly at the cap.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_62.hex_3a.Thm_Noba2021_Bridges_upperLegActualComplete
import Theorems.hex_e1.hex_64.Thm_Noba2021_Bridges_restartDriverPath
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.lowerLegActualComplete (Y : ℝ → ℝ) (p : ℝ≥0 → ℝ) (hp : IsCadlag p) (h0 : p 0=0)
    (a s : ℝ) (hs : 0 ≤ s) (hY : PathHyp Y a) (L R : StieltjesFunction ℝ)
    (hB : ∀ t, Y t-L t+R t ∈ Icc 0 a)
    (hL : L.measure {t | Y t-L t+R t < a} = 0)
    (hR : R.measure {t | 0 < Y t-L t+R t} = 0)
    (hstart : Y s-L s+R s=0)
    (hdriver : ∀ d : ℝ≥0, Y (s+d)=Y s+p d) :
    let P (t : ℝ≥0) := -p t
    let τ := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup P t-P t) a ()
    (∀ T≥s, ((T-s).toNNReal:WithTop ℝ≥0)<τ →
      L T=L s) ∧
    (∀ d : ℝ≥0, τ=(d:WithTop ℝ≥0) →
      0<d ∧ Y (s+d)-L (s+d)+R (s+d)=a ∧ R (s+d)=leftLim R (s+d)) := by sorry
