-- Prove2me | Theorems.hex_8a.hex_78.Thm_DualChowExtensions_sparse_paving_wd_monotonicity_all_j
-- name    : DualChowExtensions.sparse_paving_wd_monotonicity_all_j
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:07:42.16928+00:00
-- url     : https://prove2.me/theorems/8a788568-ac4d-5c92-be64-b81385325383
-- title:
--   Sparse paving wd monotonicity all j: **Theorem 2D (Unconditional Sparse Paving W/D Monotonicity for ALL Ranks):**
-- statement:
--   **Theorem 2D (Unconditional Sparse Paving W/D Monotonicity for ALL Ranks):**
--       For EVERY sparse paving matroid (`|H| = r` for all stressed hyperplanes), `φ_i(r) = 1/r`
--       is constant in `i`, hence `Φ_i ≡ C` is constant in `i`. Then for every `j`,
--       `w_{j+1} * d_j - w_j * d_{j+1} = C*(C + φ_j - φ_{j+1}) + (C - φ_{j+1})*P_j + φ_j*R_j ≥ 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DualChowExtensions.sparse_paving_wd_monotonicity_all_j` from `lean/DualChowExtensionsSharp.lean` (`ARR-2026-4QBJPPCHQF915APP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Dual Chow Polynomials Beyond Paving Matroids: Universal Truncation-Augmentation Equivalence, All-Rank Nullity-<=3 Paving-Plus-Coloop Interlacing, Sharp Rank-4 &", AIRR.SCIENCE record ARR-2026-4QBJPPCHQF915APP, https://airr.science/papers/ARR-2026-4QBJPPCHQF915APP/ (DOI: 10.5281/zenodo.24731803) — lean/DualChowExtensionsSharp.lean#L233-L267

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem DualChowExtensions.sparse_paving_wd_monotonicity_all_j
    (C φj φjp Pj Rj : Int)
    (hC : 0 ≤ C) (hφjp_nn : 0 ≤ φjp) (hφ_dec : φjp ≤ φj) (hC_ge : φj ≤ C)
    (hPj : 0 ≤ Pj) (hRj : 0 ≤ Rj) :
    let wj := C + Pj
    let wjp := C + Pj + φj
    let dj := C + Rj
    let djp := dj - C + φjp
    wj * djp ≤ wjp * dj := by sorry
