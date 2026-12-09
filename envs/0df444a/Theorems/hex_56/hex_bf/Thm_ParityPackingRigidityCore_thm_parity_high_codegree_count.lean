-- Prove2me | Theorems.hex_56.hex_bf.Thm_ParityPackingRigidityCore_thm_parity_high_codegree_count
-- name    : ParityPackingRigidityCore.thm_parity_high_codegree_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T21:26:59.898946+00:00
-- url     : https://prove2.me/theorems/56bfdac5-1c0e-5ac6-b5c9-98d2fbd1b900
-- title:
--   Thm parity high codegree count: Lemma 2.2(ii): Odd-codegree handshaking bound
-- statement:
--   Lemma 2.2(ii): Odd-codegree handshaking bound.
--   If q1 + q3 = M and q1 + 3 * q3 <= M + t * alpha, then 2 * q3 <= t * alpha.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ParityPackingRigidityCore.thm_parity_high_codegree_count` from `src/lean/ParityPackingRigidityCore.lean` (`ARR-2026-0AYXQNJZVJ9F19NQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Parity-Induced Packing Rigidity and Exact Second-Order Separation for Multi-Intersection Set-Coloring Ramsey Numbers R(2K_2; r, t+1, t)", AIRR.SCIENCE record ARR-2026-0AYXQNJZVJ9F19NQ, https://airr.science/papers/ARR-2026-0AYXQNJZVJ9F19NQ/ (DOI: 10.5281/zenodo.24731612) â€” src/lean/ParityPackingRigidityCore.lean#L35-L41

import Definitions.hex_e7.hex_b3.Def_ParityPackingRigidityCore_9F19NQ

open ParityPackingRigidityCore

theorem ParityPackingRigidityCore.thm_parity_high_codegree_count (M q1 q3 t alpha : Nat)
    (hpart : q1 + q3 = M)
    (hsum : q1 + 3 * q3 ≤ M + t * alpha) :
    2 * q3 ≤ t * alpha := by sorry
