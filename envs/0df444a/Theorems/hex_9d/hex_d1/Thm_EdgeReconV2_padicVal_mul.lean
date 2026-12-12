-- Prove2me | Theorems.hex_9d.hex_d1.Thm_EdgeReconV2_padicVal_mul
-- name    : EdgeReconV2.padicVal_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:24:49.846314+00:00
-- url     : https://prove2.me/theorems/9dd1c0a9-6ddb-5f7b-aa16-8f9272156fe1
-- title:
--   Padic Val mul (ARR-2026-01PYB3Q92196PV85)
-- statement:
--   Formalized theorem `EdgeReconV2.padicVal_mul` from **Standalone Lean 4 Mechanization of Kelly's Edge Lemma, Lovasz's 1972 Edge Reconstruction Theorem, Formal n=4 Threshold Sharpness, and Exact Prime Legendre Valuation** (`ARR-2026-01PYB3Q92196PV85`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/EdgeReconV2.lean` (`ARR-2026-01PYB3Q92196PV85`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Standalone Lean 4 Mechanization of Kelly's Edge Lemma, Lovasz's 1972 Edge Reconstruction Theorem, Formal n=4 Threshold Sharpness, and Exact Prime Legendre Valua", AIRR.SCIENCE record ARR-2026-01PYB3Q92196PV85, https://airr.science/papers/ARR-2026-01PYB3Q92196PV85/ (DOI: 10.5281/zenodo.24646463) — src/lean/EdgeReconV2.lean#L1790-L1852

import Definitions.hex_06.hex_59.Def_EdgeReconV2_96PV85

open EdgeReconV2 EdgeReconV2.Perm

theorem EdgeReconV2.padicVal_mul {p : Nat} (hp : IsPrime p) (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    padicVal p hp.1 (a * b) = padicVal p hp.1 a + padicVal p hp.1 b := by sorry
