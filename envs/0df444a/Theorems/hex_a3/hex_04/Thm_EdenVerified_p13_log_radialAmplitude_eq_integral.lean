-- Prove2me | Theorems.hex_a3.hex_04.Thm_EdenVerified_p13_log_radialAmplitude_eq_integral
-- name    : EdenVerified.p13_log_radialAmplitude_eq_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T15:44:52.402823+00:00
-- url     : https://prove2.me/theorems/a3046965-e4e3-5cf2-bec0-2bc158d12fb3
-- title:
--   Eden Verified: p13 log radial Amplitude eq integral
-- statement:
--   The Eden Verified construction uses the p13 log radial Amplitude eq integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Solution.lean#L1438-L1442
-- source:
--   https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Solution.lean#L1438-L1442

import Definitions.hex_dc.hex_d6.Def_Eden
import Definitions.hex_09.hex_8a.Def_Eden_Solution
set_option autoImplicit true
noncomputable section
open Set Filter
open scoped Topology
open Eden
open EdenVerified

theorem EdenVerified.p13_log_radialAmplitude_eq_integral :
    ∀ {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s),
    Real.log (radialAmplitude t s) =
      ∫ τ in (0 : ℝ)..t, radialRate (squaredRadiusEvolution τ s) := by sorry
