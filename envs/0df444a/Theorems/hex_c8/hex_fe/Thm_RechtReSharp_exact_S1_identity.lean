-- Prove2me | Theorems.hex_c8.hex_fe.Thm_RechtReSharp_exact_S1_identity
-- name    : RechtReSharp.exact_S1_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:38:12.380197+00:00
-- url     : https://prove2.me/theorems/c8fe2e16-ad0e-52de-bc75-6512cf597d54
-- title:
--   Exact S1 identity: Exact closed form of S1 numerator: 6 B1(k, n) = k(k - 1)(3n - 2k + 1)
-- statement:
--   Exact closed form of S1 numerator: 6 B1(k, n) = k(k - 1)(3n - 2k + 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RechtReSharp.exact_S1_identity` from `src/lean/RechtReSharpThreshold.lean` (`ARR-2026-00KMYD0W1K9MWAVD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Sharp Boolean-Harmonic Threshold n >= csc^2(pi/(2m)), Chebyshev Measure Rigidity, and Neumann-Laplacian Poincare Bounds for the Noncommutative AM--GM Inequa", AIRR.SCIENCE record ARR-2026-00KMYD0W1K9MWAVD, https://airr.science/papers/ARR-2026-00KMYD0W1K9MWAVD/ — src/lean/RechtReSharpThreshold.lean#L255-L261

import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD

open RechtReSharp

theorem RechtReSharp.exact_S1_identity (k : Nat) (n : Int) :
    6 * B1 k n = (k : Int) * ((k : Int) - 1) * (3 * n - 2 * (k : Int) + 1) := by sorry
