-- Prove2me | Theorems.hex_d9.hex_30.Thm_ProperDelayMajorization_signed_prefix_cascade_counterexample
-- name    : ProperDelayMajorization.signed_prefix_cascade_counterexample
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:13:28.025044+00:00
-- url     : https://prove2.me/theorems/d9302bde-2a67-5206-822d-90b8ef065338
-- title:
--   Signed prefix cascade counterexample: Signed counterexample to automatic prefix cascade (Remark following Theorem 6.3):
-- statement:
--   Signed counterexample to automatic prefix cascade (Remark following Theorem 6.3):
--       `Q = [[1, 2], [2, 1]] ⊕ [[-1, 2], [2, -1]]` has `Spr⁺(Q) = [6, 2]` and `2 s(B) = [4, 4]`.
--       Prefix `r = 2` is saturated (`6 + 2 = 4 + 4`), yet prefix `r = 1` is strictly slack (`6 > 4`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProperDelayMajorization.signed_prefix_cascade_counterexample` from `lean/ProperDelayMajorization.lean` (`ARR-2026-127X6SRKAV9ZSVFM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Proper-Delay Spectra Majorize Subspace Rotation: Exact Finsler Resource Laws for Passive Networks", AIRR.SCIENCE record ARR-2026-127X6SRKAV9ZSVFM, https://airr.science/papers/ARR-2026-127X6SRKAV9ZSVFM/ â€” lean/ProperDelayMajorization.lean#L417-L434

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem ProperDelayMajorization.signed_prefix_cascade_counterexample :
    let spr : List Int := [6, 2]
    let twoS : List Int := [4, 4]
    WeakMaj 2 twoS spr ∧
    prefixSum 2 twoS = prefixSum 2 spr ∧
    prefixSum 1 twoS < prefixSum 1 spr := by sorry
