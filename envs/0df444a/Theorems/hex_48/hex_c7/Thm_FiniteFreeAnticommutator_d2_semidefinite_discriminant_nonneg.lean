-- Prove2me | Theorems.hex_48.hex_c7.Thm_FiniteFreeAnticommutator_d2_semidefinite_discriminant_nonneg
-- name    : FiniteFreeAnticommutator.d2_semidefinite_discriminant_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:37:07.137792+00:00
-- url     : https://prove2.me/theorems/48c7b895-9ffa-51c9-bebc-f0fe9472f5ba
-- title:
--   D2 semidefinite discriminant nonneg: Theorem 3.1(a): Unconditional real-rootedness at `d = 2` whenever `a1 * a2 ≥ 0`
-- statement:
--   Theorem 3.1(a): Unconditional real-rootedness at `d = 2` whenever `a1 * a2 ≥ 0`
--       for every nonnegative defect parameter `c ≥ 0` (covering `S_2`, `O(2)`, `U(2)`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeAnticommutator.d2_semidefinite_discriminant_nonneg` from `src/lean/FiniteFreeAnticommutator.lean` (`ARR-2026-7V8XVAWJ618FDAKZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Christoffel-Darboux Duality, and Universal Weingarten Structure of the Finite Free Anticommutator", AIRR.SCIENCE record ARR-2026-7V8XVAWJ618FDAKZ, https://airr.science/papers/ARR-2026-7V8XVAWJ618FDAKZ/ — src/lean/FiniteFreeAnticommutator.lean#L123-L147

theorem FiniteFreeAnticommutator.d2_semidefinite_discriminant_nonneg (a1 a2 b1 b2 k c : Int)
    (hk : 0 ≤ k) (hc : 0 ≤ c) (ha : 0 ≤ a1 * a2) :
    let s1 := a1 + a2
    let s2 := a1 * a2
    let t1 := b1 + b2
    let t2 := b1 * b2
    0 ≤ k * ((s1 * s1) * (t1 * t1) - 16 * s2 * t2) +
        c * (((a1 - a2) * (a1 - a2)) * ((b1 - b2) * (b1 - b2))) := by sorry
