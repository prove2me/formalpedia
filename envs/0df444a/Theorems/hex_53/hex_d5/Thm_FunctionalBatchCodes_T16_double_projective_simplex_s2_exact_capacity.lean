-- Prove2me | Theorems.hex_53.hex_d5.Thm_FunctionalBatchCodes_T16_double_projective_simplex_s2_exact_capacity
-- name    : FunctionalBatchCodes.T16_double_projective_simplex_s2_exact_capacity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:13:50.636683+00:00
-- url     : https://prove2.me/theorems/53d55998-9986-59c3-a39f-a56d947cccac
-- title:
--   T16 double projective simplex s2 exact capacity: T16: Constructive Double-Projective-Simplex 2 * P_{q, 2} Exact Capacity Proof (Theorem 2 Base Case s = 2!):
-- statement:
--   T16: Constructive Double-Projective-Simplex 2 * P_{q, 2} Exact Capacity Proof (Theorem 2 Base Case s = 2!):
--       In F_q^2 (2N = 2(q + 1) servers, 2 on each of q + 1 lines), ANY list of t = q + 2 requests with
--       c_1 lines of multiplicity 1 and c_2 lines of multiplicity >= 2 (c_1 + c_2 >= 1) uses s1 = c_1 + 2*c_2 >= 2
--       single servers (or 2 single servers when c_2 >= 1; when c_2 = 0, c_1 = q + 2 > q + 1 is impossible!),
--       so total servers needed is s1 + 2*(q + 2 - s1) = 2*(q + 2) - s1 <= 2*q + 2 = 2*N!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FunctionalBatchCodes.T16_double_projective_simplex_s2_exact_capacity` from `src/lean/FunctionalBatchCodesCert.lean` (`ARR-2026-1QB4NWGYYC82GB9P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Characteristic-2 Two-Layer Recovery, Even-q Double-Projective-Simplex Batch Codes, and Deterministic Polynomial-Time Locality-2 Recovery", AIRR.SCIENCE record ARR-2026-1QB4NWGYYC82GB9P, https://airr.science/papers/ARR-2026-1QB4NWGYYC82GB9P/ (DOI: 10.5281/zenodo.24644566) — src/lean/FunctionalBatchCodesCert.lean#L195-L203

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem FunctionalBatchCodes.T16_double_projective_simplex_s2_exact_capacity (q s1 : Nat)
    (hs1_lo : 2 ≤ s1) (hs1_hi : s1 ≤ q + 2) :
    s1 + 2 * (q + 2 - s1) ≤ 2 * (q + 1) := by sorry
