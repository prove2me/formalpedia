-- Prove2me | Theorems.hex_d5.hex_bf.Thm_BealCycle19_bvy_d3_d9_exact_invariants_and_3torsion
-- name    : BealCycle19.bvy_d3_d9_exact_invariants_and_3torsion
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:26:33.239921+00:00
-- url     : https://prove2.me/theorems/d5bf366e-84cf-5b3d-b7f2-ba649fe91b13
-- title:
--   Bvy d3 d9 exact invariants and 3torsion: ! ### Theorem 2: Exact Symbolic Invariants & Rational 3-Torsion of E_BVY,3 and E_BVY,9
-- statement:
--   ! ### Theorem 2: Exact Symbolic Invariants & Rational 3-Torsion of E_BVY,3 and E_BVY,9
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BealCycle19.bvy_d3_d9_exact_invariants_and_3torsion` from `BealCycle19.lean` (`ARR-2026-7H51110RDQ844TMA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "145-Dimensional 8-Prime CRT Resultants on S_2(Gamma_0(1323))+, Complete All-Prime Resolution of x^{ell*r} + y^{ell*s} = 7^k z^3 (ell >= 11) and x^{ell*r} + y^{e", AIRR.SCIENCE record ARR-2026-7H51110RDQ844TMA, https://airr.science/papers/ARR-2026-7H51110RDQ844TMA/ — BealCycle19.lean#L68-L105

theorem BealCycle19.bvy_d3_d9_exact_invariants_and_3torsion (u v z : Int) :
    (u + v = 3 * z ^ 3 →
      let a1 := 9 * z
      let a3 := 9 * u
      let b2 := a1 * a1
      let b4 := a1 * a3
      let b6 := a3 * a3
      let c4 := b2 * b2 - 24 * b4
      let c6 := -b2 ^ 3 + 36 * b2 * b4 - 216 * b6
      let m : Int := 0
      c4 = 243 * z * (u + 9 * v) ∧
      c4 ^ 3 - c6 ^ 2 = 1728 * (177147 * u ^ 3 * v) ∧
      (0 : Int) ^ 2 + a1 * 0 * 0 + a3 * 0 = 0 ^ 3 ∧
      (-a3) ^ 2 + a1 * 0 * (-a3) + a3 * (-a3) = 0 ^ 3 ∧
      m ^ 2 + a1 * m - 2 * 0 = 0 ∧
      -(m * (0 - 0) + 0 + a1 * 0 + a3) = -a3 ∧
      (u ≠ 0 → a3 ≠ 0)) ∧
    (u + v = 9 * z ^ 3 →
      let a1 := 9 * z
      let a3 := 3 * u
      let b2 := a1 * a1
      let b4 := a1 * a3
      let b6 := a3 * a3
      let c4 := b2 * b2 - 24 * b4
      let c6 := -b2 ^ 3 + 36 * b2 * b4 - 216 * b6
      let m : Int := 0
      c4 = 81 * z * (u + 9 * v) ∧
      c4 ^ 3 - c6 ^ 2 = 1728 * (2187 * u ^ 3 * v) ∧
      (0 : Int) ^ 2 + a1 * 0 * 0 + a3 * 0 = 0 ^ 3 ∧
      (-a3) ^ 2 + a1 * 0 * (-a3) + a3 * (-a3) = 0 ^ 3 ∧
      m ^ 2 + a1 * m - 2 * 0 = 0 ∧
      -(m * (0 - 0) + 0 + a1 * 0 + a3) = -a3 ∧
      (u ≠ 0 → a3 ≠ 0)) := by sorry
