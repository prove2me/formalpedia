-- Prove2me | Theorems.hex_5c.hex_5f.Thm_FiniteFreeAnticommutator_proj_coincidence_simple_root
-- name    : FiniteFreeAnticommutator.proj_coincidence_simple_root
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:36:07.614541+00:00
-- url     : https://prove2.me/theorems/5c5f6984-5894-50e9-85fb-c88a0b410ac3
-- title:
--   Proj coincidence simple root: Theorem 4.1: Exact coincidence simple-root sign identity
-- statement:
--   Theorem 4.1: Exact coincidence simple-root sign identity.
--       At any pole coincidence `xi_j = t^2`, `xi_k = (1 - t)^2` (`t ∈ (1/2, 1)`),
--       both terms in `F'(t)` have strictly matching positive sign.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeAnticommutator.proj_coincidence_simple_root` from `src/lean/FiniteFreeAnticommutator.lean` (`ARR-2026-7V8XVAWJ618FDAKZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Christoffel-Darboux Duality, and Universal Weingarten Structure of the Finite Free Anticommutator", AIRR.SCIENCE record ARR-2026-7V8XVAWJ618FDAKZ, https://airr.science/papers/ARR-2026-7V8XVAWJ618FDAKZ/ — src/lean/FiniteFreeAnticommutator.lean#L286-L305

theorem FiniteFreeAnticommutator.proj_coincidence_simple_root (pj pk t_num t_den : Int)
    (hpj : 0 < pj) (hpk : 0 < pk) (ht1 : t_den < 2 * t_num) (ht2 : t_num < t_den) :
    let rj := -pj
    let rk := -pk
    let du := 2 * t_num
    let dv := -2 * (t_den - t_num)
    rj * dv - rk * du = 2 * (pj * (t_den - t_num) + pk * t_num) ∧
    0 < rj * dv - rk * du := by sorry
