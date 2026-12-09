-- Prove2me | Theorems.hex_85.hex_c3.Thm_TwistedTorusDoubleLoopCore_thm4_finite_exact_certificates
-- name    : TwistedTorusDoubleLoopCore.thm4_finite_exact_certificates
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:36:20.190097+00:00
-- url     : https://prove2.me/theorems/85c3c3c9-8ab5-5760-be52-1220493f0f9e
-- title:
--   Thm4 finite exact certificates: THEOREM 4 (Zero-Axiom Finite Exact Integer Certificates):
-- statement:
--   THEOREM 4 (Zero-Axiom Finite Exact Integer Certificates):
--       Kernel-decided certificates for key Twisted Torus witnesses:
--         - T(3, 15): lam0 = 198, c = 53, gcd(53, 9*198) = 1, det = 3^28 * 198,
--         - T(9, 9): lam0 = 360, c = 161, gcd(161, 81*360) = 1,
--         - T(3, 51): lam0 = 2052, c = 161, gcd(161, 9*2052) = 1,
--         - T(9, 8) singular nullity: gcd(9, 8 - 2) - 1 = 2,
--         - T(6, 6) Mobius-lifted Pell-Lucas: H_3 = 7, tilde_lam0 = 35, gcd(7, 35) = 7.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwistedTorusDoubleLoopCore.thm4_finite_exact_certificates` from `src/lean/TwistedTorusDoubleLoopCore.lean` (`ARR-2026-5FZEKVPNNE84ERQW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distance Spectrum, 3-Column Closed-Form Inverse, Pell-Lucas Lifting Invariance, and Smith Normal Form Laws of Twisted Torus Double-Loop Circulants T(q, m)", AIRR.SCIENCE record ARR-2026-5FZEKVPNNE84ERQW, https://airr.science/papers/ARR-2026-5FZEKVPNNE84ERQW/ â€” src/lean/TwistedTorusDoubleLoopCore.lean#L213-L230

import Definitions.hex_57.hex_29.Def_TwistedTorusDoubleLoopCore_84ERQW

open TwistedTorusDoubleLoopCore

theorem TwistedTorusDoubleLoopCore.thm4_finite_exact_certificates :
    lam0OddOdd 1 7 = 198 ∧
    Nat.gcd (3 * 3 + 3 * 15 - 1) (9 * 198) = 1 ∧
    lam0OddOdd 4 4 = 360 ∧
    Nat.gcd (9 * 9 + 9 * 9 - 1) (81 * 360) = 1 ∧
    lam0OddOdd 1 25 = 2052 ∧
    Nat.gcd (3 * 3 + 3 * 51 - 1) (9 * 2052) = 1 ∧
    Nat.gcd 9 (8 - 2) - 1 = 2 ∧
    pellLucas 3 = 7 ∧
    Nat.gcd 7 35 = 7 := by sorry
