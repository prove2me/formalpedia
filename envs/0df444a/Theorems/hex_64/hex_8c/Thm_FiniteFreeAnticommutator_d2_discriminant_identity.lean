-- Prove2me | Theorems.hex_64.hex_8c.Thm_FiniteFreeAnticommutator_d2_discriminant_identity
-- name    : FiniteFreeAnticommutator.d2_discriminant_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:35:12.695253+00:00
-- url     : https://prove2.me/theorems/648c434a-ec7b-530b-9d50-e24e155006d0
-- title:
--   D2 discriminant identity: Theorem 3.1(a): Exact `d = 2` discriminant decomposition
-- statement:
--   Theorem 3.1(a): Exact `d = 2` discriminant decomposition
--       `s1^2 t1^2 - 16 s2 t2 = (a1 - a2)^2 t1^2 + 4 a1 a2 (b1 - b2)^2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeAnticommutator.d2_discriminant_identity` from `src/lean/FiniteFreeAnticommutator.lean` (`ARR-2026-7V8XVAWJ618FDAKZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Christoffel-Darboux Duality, and Universal Weingarten Structure of the Finite Free Anticommutator", AIRR.SCIENCE record ARR-2026-7V8XVAWJ618FDAKZ, https://airr.science/papers/ARR-2026-7V8XVAWJ618FDAKZ/ — src/lean/FiniteFreeAnticommutator.lean#L112-L121

theorem FiniteFreeAnticommutator.d2_discriminant_identity (a1 a2 b1 b2 : Int) :
    let s1 := a1 + a2
    let s2 := a1 * a2
    let t1 := b1 + b2
    let t2 := b1 * b2
    (s1 * s1) * (t1 * t1) - 16 * s2 * t2 =
      (a1 - a2) * (a1 - a2) * (t1 * t1) + 4 * (a1 * a2) * ((b1 - b2) * (b1 - b2)) := by sorry
