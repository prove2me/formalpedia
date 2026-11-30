-- Prove2me | Theorems.hex_7a.hex_f5.Thm_APSCounting893_Main_scaled_prime_rational_bit_polynomial_time
-- name    : APSCounting893.Main.scaled_prime_rational_bit_polynomial_time
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:21:03.292063+00:00
-- url     : https://prove2.me/theorems/7af5a53e-f75f-580e-97ed-8d857ecc3731
-- title:
--   Uniform bit access to scaled fractions with any prime denominator
-- statement:
--   There is one native polynomial-time Boolean function on binary encodings which, for every nonnegative numerator $a$, prime denominator $p$, binary precision $H$, and requested bit index $q$, returns
--   $$
--   \operatorname{bit}_q\!\left(\left\lfloor\frac{a2^H}{p}\right\rfloor\right).
--   $$
--   The statement includes the prime $p=2$, precision zero, and all high output bits, even when writing the scaled quotient explicitly would require exponentially many symbols.
--
--   This supplies dyadic CRT summand bits after extending a basis by any new prime. The even prime is handled by binary shifts, while odd primes use the proved modular-power bit formula.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, Section 4, Lemma 4.2 and its use for x_i h_i/m_i in Lemma 4.3, p. 10, https://www.cs.rutgers.edu/~allender/papers/division.pdf. Uniform binary-precision bit implementation, including denominator two for the basis-extension step in Lemma 4.4.

import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Data.Nat.Prime.Basic
set_option autoImplicit false
open Turing.MultiTapeTM

theorem APSCounting893.Main.scaled_prime_rational_bit_polynomial_time :
    ∃ f : ℕ × (ℕ × (ℕ × ℕ)) → Bool,
      ComputableInPolyTime f (encPair encNat (encPair encNat (encPair encNat encNat))) encBool ∧
      ∀ a p H q : ℕ,p.Prime → f (a,p,H,q)=(a*2^H/p).testBit q := by sorry
