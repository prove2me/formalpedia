-- Prove2me | Theorems.hex_62.hex_3a.Thm_Noba2021_Bridges_upperLegActualComplete
-- name    : Noba2021.Bridges.upperLegActualComplete
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:01:24.207057+00:00
-- url     : https://prove2.me/theorems/623a599d-15f0-5f63-9290-fd28d1684bc3
-- title:
--   Full chronological upper episode of the actual reflected reserve
-- statement:
--   Restarting at the cap makes the next downcrossing strictly later. Injections stay fixed before it, and the episode ends at zero with no dividend atom.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_91.hex_2f.Thm_Noba2021_Bridges_upperLegActualPrefix
import Theorems.hex_9f.hex_0a.Thm_Noba2021_Bridges_upperLegOppositeContact
import Theorems.hex_19.hex_41.Thm_Noba2021_Bridges_strictCrossingAnchorFacts
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.upperLegActualComplete (Y : ℝ → ℝ) (p : ℝ≥0 → ℝ) (hp : IsCadlag p) (h0 : p 0=0)
    (a s : ℝ) (hs : 0 ≤ s) (hY : PathHyp Y a) (L R : StieltjesFunction ℝ)
    (hB : ∀ t, Y t-L t+R t ∈ Icc 0 a)
    (hL : L.measure {t | Y t-L t+R t < a} = 0)
    (hR : R.measure {t | 0 < Y t-L t+R t} = 0)
    (hstart : Y s-L s+R s=a)
    (hdriver : ∀ d : ℝ≥0, Y (s+d)=Y s+p d) :
    let τ := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) a ()
    (∀ T≥s, ((T-s).toNNReal:WithTop ℝ≥0)<τ →
      R T=R s) ∧
    (∀ d : ℝ≥0, τ=(d:WithTop ℝ≥0) →
      0<d ∧ Y (s+d)-L (s+d)+R (s+d)=0 ∧ L (s+d)=leftLim L (s+d)) := by sorry
