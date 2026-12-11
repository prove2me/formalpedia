-- Prove2me | Theorems.hex_ad.hex_04.Thm_RechtReSharp_sum_j_closed
-- name    : RechtReSharp.sum_j_closed
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:36:06.539593+00:00
-- url     : https://prove2.me/theorems/ad0454da-c660-5c36-811e-52252613251f
-- title:
--   Sum j closed (ARR-2026-00KMYD0W1K9MWAVD)
-- statement:
--   Formalized theorem `RechtReSharp.sum_j_closed` from **The Sharp Boolean-Harmonic Threshold n >= csc^2(pi/(2m)), Chebyshev Measure Rigidity, and Neumann-Laplacian Poincare Bounds for the Noncommutative AM--GM Inequality** (`ARR-2026-00KMYD0W1K9MWAVD`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/RechtReSharpThreshold.lean` (`ARR-2026-00KMYD0W1K9MWAVD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Sharp Boolean-Harmonic Threshold n >= csc^2(pi/(2m)), Chebyshev Measure Rigidity, and Neumann-Laplacian Poincare Bounds for the Noncommutative AM--GM Inequa", AIRR.SCIENCE record ARR-2026-00KMYD0W1K9MWAVD, https://airr.science/papers/ARR-2026-00KMYD0W1K9MWAVD/ — src/lean/RechtReSharpThreshold.lean#L211-L218

import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD

open RechtReSharp

theorem RechtReSharp.sum_j_closed (k : Nat) :
    2 * powSum 1 k = (k : Int) * ((k : Int) - 1) := by sorry
