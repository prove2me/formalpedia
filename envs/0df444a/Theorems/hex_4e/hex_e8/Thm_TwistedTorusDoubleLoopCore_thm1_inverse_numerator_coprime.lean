-- Prove2me | Theorems.hex_4e.hex_e8.Thm_TwistedTorusDoubleLoopCore_thm1_inverse_numerator_coprime
-- name    : TwistedTorusDoubleLoopCore.thm1_inverse_numerator_coprime
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:36:40.459619+00:00
-- url     : https://prove2.me/theorems/4ee83ca7-977c-556d-a7c2-6b20db22d5b4
-- title:
--   Thm1 inverse numerator coprime: THEOREM 1 (Unconditional Coprimality of 3-Column Inverse Numerator):
-- statement:
--   THEOREM 1 (Unconditional Coprimality of 3-Column Inverse Numerator):
--       For ALL odd q = 2p + 1 and odd m = 2r + 1, with c = q^2 + q*m - 1:
--         (1) gcd(c, q) = 1,
--         (2) gcd(c, lam0(q, m)) = 1,
--         (3) gcd(c, q^2 * lam0(q, m)) = 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwistedTorusDoubleLoopCore.thm1_inverse_numerator_coprime` from `src/lean/TwistedTorusDoubleLoopCore.lean` (`ARR-2026-5FZEKVPNNE84ERQW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distance Spectrum, 3-Column Closed-Form Inverse, Pell-Lucas Lifting Invariance, and Smith Normal Form Laws of Twisted Torus Double-Loop Circulants T(q, m)", AIRR.SCIENCE record ARR-2026-5FZEKVPNNE84ERQW, https://airr.science/papers/ARR-2026-5FZEKVPNNE84ERQW/ â€” src/lean/TwistedTorusDoubleLoopCore.lean#L100-L146

import Definitions.hex_57.hex_29.Def_TwistedTorusDoubleLoopCore_84ERQW

open TwistedTorusDoubleLoopCore

theorem TwistedTorusDoubleLoopCore.thm1_inverse_numerator_coprime (p r : Nat) :
    let q := 2 * p + 1
    let m := 2 * r + 1
    let c := q * q + q * m - 1
    Nat.gcd c q = 1 ∧
    Nat.gcd c (lam0OddOdd p r) = 1 ∧
    Nat.gcd c (q * q * lam0OddOdd p r) = 1 := by sorry
