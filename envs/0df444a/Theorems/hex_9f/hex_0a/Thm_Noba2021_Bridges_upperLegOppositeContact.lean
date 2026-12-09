-- Prove2me | Theorems.hex_9f.hex_0a.Thm_Noba2021_Bridges_upperLegOppositeContact
-- name    : Noba2021.Bridges.upperLegOppositeContact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:52:42.628231+00:00
-- url     : https://prove2.me/theorems/9f0a9613-109b-588c-b753-fa67b489444a
-- title:
--   Exact opposite-side contact at the end of an upper-reflected leg
-- statement:
--   The attained drawdown is at least the band width. The upper running maximum does not jump there, so the pre-control reserve is nonpositive and Stieltjes clipping puts it exactly at zero without a dividend atom.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Theorems.hex_8d.hex_8b.Thm_Noba2021_Bridges_runningSupUnchangedAtDrawdown
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_6c.hex_c6.Thm_Noba2021_Bridges_stieltjesPostJumpClip
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.upperLegOppositeContact (Y : ℝ → ℝ) (p : ℝ≥0 → ℝ) (hp : IsCadlag p) (h0 : p 0=0)
    (a s : ℝ) (d : ℝ≥0) (hd : 0 < d) (ha : 0 < a) (L R : StieltjesFunction ℝ)
    (hband : ∀ t, Y t-L t+R t ∈ Icc 0 a)
    (hL : L.measure {t | Y t-L t+R t < a} = 0)
    (hR : R.measure {t | 0 < Y t-L t+R t} = 0)
    (hstart : Y s-L s+R s=a)
    (hdriver : Y (s+d)=Y s+p d)
    (hpath : ∀ t ∈ Ico s (s+d),
      L t=L s+LevyExtrema.SBA.runSup p (t-s).toNNReal ∧ R t=R s)
    (hdown : a ≤ LevyExtrema.SBA.runSup p d-p d) :
    Y (s+d)-L (s+d)+R (s+d)=0 ∧ L (s+d)=leftLim L (s+d) := by sorry
