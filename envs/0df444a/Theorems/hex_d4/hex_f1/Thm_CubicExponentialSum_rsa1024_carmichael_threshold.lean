-- Prove2me | Theorems.hex_d4.hex_f1.Thm_CubicExponentialSum_rsa1024_carmichael_threshold
-- name    : CubicExponentialSum.rsa1024_carmichael_threshold
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T09:35:18.768632+00:00
-- url     : https://prove2.me/theorems/d4f1313c-64ea-5016-bf5d-19a0223a17ca
-- title:
--   A conditional cubic-sum threshold for the RSA-1024 Carmichael bit
-- statement:
--   Let $N$ be the published RSA-1024 challenge integer, and assume $N=pq$ for distinct primes $p,q$. For a unit $a$ modulo $N$, define
--
--   $$
--   W_N(a)=\sum_{x\bmod N}\exp(2\pi i a x^3/N).
--   $$
--
--   If a complex number $z$ satisfies $|z-W_N(a)|<1/32$, then
--
--   $$
--   |z|>\frac1{32}\quad\Longleftrightarrow\quad 3\mid\lambda(N),
--   $$
--
--   where $\lambda$ is the Carmichael function. The hypothesis supplies the approximation. The theorem gives a criterion for the divisibility bit from that approximation, and leaves the value of the bit open for the challenge integer.
--
--   The modulus is listed in [Avi Kak, *Computer and Network Security*, Lecture 12, §12.10.1, p. 82](https://engineering.purdue.edu/kak/compsec/NewLectures/Lecture12.pdf#page=82). The [prime-local cubic-sum gap](https://prove2.me/theorems/98e9b6ee-6c74-5fe6-8593-5f56341082af) gives the nonzero-case bound.
-- source:
--   Corollary of CubicExponentialSum.prime_gap. Modulus: Avi Kak, Computer and Network Security, Lecture 12, §12.10.1, p. 82, https://engineering.purdue.edu/kak/compsec/NewLectures/Lecture12.pdf#page=82

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
open scoped BigOperators

theorem CubicExponentialSum.rsa1024_carmichael_threshold (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hne : p ≠ q)
    (hN : p * q =
      135066410865995223349603216278805969938881475605667027524485143851526510604859533833940287150571909441798207282164471551373680419703964191743046496589274256239341020864383202110372958725762358509643110564073501508187510676594629205563685529475213500852879416377328533906109750544334999811150056977236890927563)
    (a : ZMod (p * q)) (ha : IsUnit a) (z : ℂ)
    (herr : ‖z - (∑ x : ZMod (p * q), ZMod.stdAddChar (a * x ^ 3))‖ < 1 / 32) :
    (1 / 32 : ℝ) < ‖z‖ ↔ 3 ∣ ArithmeticFunction.carmichael (p * q) := by sorry
