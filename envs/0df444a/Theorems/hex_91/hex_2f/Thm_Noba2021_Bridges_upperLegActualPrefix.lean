-- Prove2me | Theorems.hex_91.hex_2f.Thm_Noba2021_Bridges_upperLegActualPrefix
-- name    : Noba2021.Bridges.upperLegActualPrefix
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:53:00.1695+00:00
-- url     : https://prove2.me/theorems/912f7d34-aa94-51af-9c8c-a31110098fe9
-- title:
--   Actual regulator prefix from the upper cap until the next drawdown
-- statement:
--   Combine exact restart and flat-prehistory supremum transfer. Dividends follow the running supremum and injections stay fixed before the next downcrossing.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_93.hex_3d.Thm_Noba2021_Bridges_stieltjesRestartCanonical
import Theorems.hex_44.hex_0d.Thm_Noba2021_Bridges_drawdownSilenceLeg
import Theorems.hex_8e.hex_57.Thm_Noba2021_Bridges_oneSidedReflectionPrefix
import Theorems.hex_d3.hex_db.Thm_Noba2021_Bridges_runningOverrunCompensation
import Theorems.hex_91.hex_2d.Thm_Noba2021_Bridges_shiftedRealRunningSup
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.upperLegActualPrefix (Y : ℝ → ℝ) (p : ℝ≥0 → ℝ) (hp : IsCadlag p) (h0 : p 0=0)
    (a s T : ℝ) (hs : 0 ≤ s) (hY : PathHyp Y a) (L R : StieltjesFunction ℝ)
    (hB : ∀ t, Y t-L t+R t ∈ Icc 0 a)
    (hL : L.measure {t | Y t-L t+R t < a} = 0)
    (hR : R.measure {t | 0 < Y t-L t+R t} = 0)
    (hYp : ∀ t, Y (max s t)+(-L s+R s) = a+p (t-s).toNNReal)
    (hT : ((T-s).toNNReal:WithTop ℝ≥0) <
      firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) a ()) :
    ∀ t ∈ Icc s T,
      L t=L s+LevyExtrema.SBA.runSup p (t-s).toNNReal ∧ R t=R s := by sorry
