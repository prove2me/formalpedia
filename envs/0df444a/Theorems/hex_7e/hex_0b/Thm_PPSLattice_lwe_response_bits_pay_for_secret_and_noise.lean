-- Prove2me | Theorems.hex_7e.hex_0b.Thm_PPSLattice_lwe_response_bits_pay_for_secret_and_noise
-- name    : PPSLattice.lwe_response_bits_pay_for_secret_and_noise
-- status  : Proved
-- author  : @studer
-- created : 2026-12-09T00:49:06.431458+00:00
-- url     : https://prove2.me/theorems/7e0bbe90-5eb6-5583-9678-ca4fc19521bb
-- title:
--   Response-bit surplus for a finite LWE generator
-- statement:
--   Under the mission LWE regime, low bits of a quadratic batch of responses give more bits than the private secret and finite Gaussian tickets consume. The generator can keep the fair matrix tape unchanged, so the public matrix contributes the same number of bits to its input and output.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, LWE Assumption 3.4 and Corollary 4.30.

import Definitions.hex_49.hex_6d.Def_PPSLattice_LWERegime
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Filter
set_option autoImplicit false

theorem PPSLattice.lwe_response_bits_pay_for_secret_and_noise {ε : ℝ} (hε : 0 < ε) {q χ : ℕ → ℕ}
    (h : PPSLattice.LWERegime ε q χ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let r := (n+2).size^2
      let b := (q n).size+r
      let T := 2*(χ n)^2+r+1
      let e := 2*r+(2*T+1).size
      let w := (q n).size-r-1
      let m := (n+2)^2
      b*n + e*m + 1 ≤ w*m := by sorry
