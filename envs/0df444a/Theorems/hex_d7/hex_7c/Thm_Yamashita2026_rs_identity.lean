-- Prove2me | Theorems.hex_d7.hex_7c.Thm_Yamashita2026_rs_identity
-- name    : Yamashita2026.rs_identity
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T13:40:31.609521+00:00
-- url     : https://prove2.me/theorems/d77ccdbe-c97a-584b-b698-18a589a0ba7d
-- title:
--   Proof of Theorem 2: |<(A - <A>)(B - <B>)>|^2 = Cov(A,B)^2 + |<[A,B]>|^2/4
-- statement:
--   For a state rho and Hermitian A, B, with the shifted observables A - <A>I and B - <B>I, |<(A - <A>)(B - <B>)>_rho|^2 = Cov_rho(A,B)^2 + (1/4)|<[A,B]>_rho|^2.
-- source:
--   H. Yamashita, K. Koshihara, A. Mayumi and G. Kimura, Separating State Dependence from Noncommutativity in Quantum Uncertainty Relations, arXiv:2611.38371 (2026), Section 2, proof of Theorem 2

import Definitions.hex_00.hex_43.Def_Yamashita2026_Defs
import Mathlib

namespace Yamashita2026

open Matrix
open scoped ComplexOrder

theorem rs_identity {d : ℕ} (ρ A B : Mat d) (hρ : IsState ρ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    ‖expect ρ ((A - (expect ρ A).re • (1 : Mat d)) * (B - (expect ρ B).re • (1 : Mat d)))‖ ^ 2
      = covariance ρ A B ^ 2 + ‖expect ρ (comm A B)‖ ^ 2 / 4 := by
  sorry

end Yamashita2026
