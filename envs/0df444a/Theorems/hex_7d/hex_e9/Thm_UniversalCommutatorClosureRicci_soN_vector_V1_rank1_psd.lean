-- Prove2me | Theorems.hex_7d.hex_e9.Thm_UniversalCommutatorClosureRicci_soN_vector_V1_rank1_psd
-- name    : UniversalCommutatorClosureRicci.soN_vector_V1_rank1_psd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:29:28.73221+00:00
-- url     : https://prove2.me/theorems/7de9972b-795a-5a54-bf0c-9376cb9286f7
-- title:
--   So N vector V1 rank1 psd: Theorem 8 (Exact All-`N` Rank-1 PSD Identity for the `O(N)` Vector `V_1` Block of `so(N)`):
-- statement:
--   Theorem 8 (Exact All-`N` Rank-1 PSD Identity for the `O(N)` Vector `V_1` Block of `so(N)`):
--       In the `2x2` `V_1` block of `L_{so(N)}^{vec}`, scaling `(Q_1^{(V_1)}, Q_2^{(V_1)})` by `4` and
--       evaluating `4*N*(4*Q_2^{(V_1)} - 4*kappa_V*Q_1^{(V_1)})` at `kappa_V = (N^2 - 2*N + 16)/(4*N)`
--       yields the exact rank-1 positive-semidefinite square
--       `2 * (N - 1) * (N - 2) * (N + 2) * ((N + 4)*x + (N - 4)*y)^2 >= 0` for ALL `N >= 3, x, y in Z`,
--       attained by `z_* = -(N - 4)*v_S + (N + 4)*v_A` with exact norm `4*(z_*^T Q_1 z_*) = 32*(N - 1)*N^2 > 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `UniversalCommutatorClosureRicci.soN_vector_V1_rank1_psd` from `lean/UniversalCommutatorClosureRicci.lean` (`ARR-2026-66QFBXGVM58MPV18`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Degree-2 Commutator-Closure Criterion for Complete Bakry-Emery Finiteness, Exact All-(N, lambda) su(N) Cartan-Berger Curvature, so(N) Three-Level Spec", AIRR.SCIENCE record ARR-2026-66QFBXGVM58MPV18, https://airr.science/papers/ARR-2026-66QFBXGVM58MPV18/ — lean/UniversalCommutatorClosureRicci.lean#L180-L213

import Definitions.hex_8f.hex_af.Def_UniversalCommutatorClosureRicci_8MPV18

open UniversalCommutatorClosureRicci

theorem UniversalCommutatorClosureRicci.soN_vector_V1_rank1_psd (N x y : Int) (hN : 3 ≤ N) :
    let q1_11 := 2 * (N - 1) * (N + 2) * (N + 2)
    let q1_12 := 2 * (N - 1) * (N + 2) * (N - 2)
    let q1_22 := 2 * (N - 1) * (N - 2) * (N - 2)
    let q2_11 := (N - 1) * (N + 2) * (N * N + 3 * N + 6)
    let q2_12 := (N - 1) * (N - 1) * (N + 2) * (N - 2)
    let q2_22 := (N - 1) * (N - 2) * (N * N - 5 * N + 10)
    let k_num := N * N - 2 * N + 16
    let m11 := 4 * N * q2_11 - k_num * q1_11
    let m12 := 4 * N * q2_12 - k_num * q1_12
    let m22 := 4 * N * q2_22 - k_num * q1_22
    (m11 * x * x + 2 * m12 * x * y + m22 * y * y =
      2 * (N - 1) * (N - 2) * (N + 2) * (((N + 4) * x + (N - 4) * y) * ((N + 4) * x + (N - 4) * y))) ∧
    (0 ≤ m11 * x * x + 2 * m12 * x * y + m22 * y * y) ∧
    (let zx := -(N - 4); let zy := N + 4;
      q1_11 * zx * zx + 2 * q1_12 * zx * zy + q1_22 * zy * zy = 32 * (N - 1) * N * N) := by sorry
