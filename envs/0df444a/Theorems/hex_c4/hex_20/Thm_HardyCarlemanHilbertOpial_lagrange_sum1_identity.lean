-- Prove2me | Theorems.hex_c4.hex_20.Thm_HardyCarlemanHilbertOpial_lagrange_sum1_identity
-- name    : HardyCarlemanHilbertOpial.lagrange_sum1_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T10:57:29.892977+00:00
-- url     : https://prove2.me/theorems/c420fb28-a8dc-539f-8985-5137be4cc75b
-- title:
--   Lagrange sum1 identity: Exact Lagrange identity for 1-indexed sums:
-- statement:
--   Exact Lagrange identity for 1-indexed sums:
--       `N * ∑_{k=1}^N g_k^2 - (∑_{k=1}^N g_k)^2 = ∑_{1 ≤ i < j ≤ N} (g_i - g_j)^2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HardyCarlemanHilbertOpial.lagrange_sum1_identity` from `src/lean/HardyCarlemanHilbertOpial.lean` (`ARR-2026-6MNXQW8YX096Q98H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Mid", AIRR.SCIENCE record ARR-2026-6MNXQW8YX096Q98H, https://airr.science/papers/ARR-2026-6MNXQW8YX096Q98H/ — src/lean/HardyCarlemanHilbertOpial.lean#L947-L959

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem HardyCarlemanHilbertOpial.lagrange_sum1_identity (g : Nat → Int) :
    ∀ N : Nat,
      (N : Int) * sum1 (fun k => g k ^ 2) N - (sum1 g N) ^ 2
        = sumPairs (fun i j => (g i - g j) ^ 2) N := by sorry
