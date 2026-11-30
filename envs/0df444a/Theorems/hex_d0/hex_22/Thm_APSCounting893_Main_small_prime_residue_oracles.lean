-- Prove2me | Theorems.hex_d0.hex_22.Thm_APSCounting893_Main_small_prime_residue_oracles
-- name    : APSCounting893.Main.small_prime_residue_oracles
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:25:51.634146+00:00
-- url     : https://prove2.me/theorems/d022ce14-e20d-5803-846c-8b7db2cfac79
-- title:
--   Prime-residue generators and discrete logarithms at fixed counting levels
-- statement:
--   The explicit binary logarithm routine has its value graph at counting level eight, and the explicit binary generator routine has its value graph at level ten:
--   $$\operatorname{Graph}(\mathrm{Log})\in C_8P,\qquad\operatorname{Graph}(\mathrm{Gen})\in C_{10}P.$$
--   On every binary input word $x$, both outputs use at most $|x|+1$ bits. For every prime $p$, the computed generator $g=\mathrm{Gen}(\operatorname{bits}(p))$ satisfies $0<g<p$. For every nonzero residue $a<p$, the computed exponent $e=\mathrm{Log}(p,g,a)$ satisfies
--   $$0\le e<p-1,\qquad g^e\bmod p=a.$$
--   These are ordinary uniform finite-machine hierarchy statements. No discrete-logarithm or generator oracle is assumed. The prime $p=2$ and exponent zero are included. This interface supplies bounded arithmetic values for the CRT multiplication stage.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, author manuscript Section 4, Steps 2–3, pp. 9–11, https://www.cs.rutgers.edu/~allender/papers/division.pdf. The explicit bounded searches and finite-machine interfaces support Agarwal, Hari, Pandey and Shukla, STOC 2027 submission #893, Theorem 6.4, pp. 25–26.

import Definitions.hex_b4.hex_fa.Def_APSCounting893_Main_SmallPrimeResidueOracles
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.small_prime_residue_oracles :
    AtCHLevel 8 (NaturalGraphLanguage discreteLogValue) ∧
    AtCHLevel 10 (NaturalGraphLanguage generatorValue) ∧
    (∀ x : Word,(discreteLogValue x).bits.length ≤ x.length+1 ∧
      (generatorValue x).bits.length ≤ x.length+1) ∧
    ∀ p : ℕ,p.Prime →
      0 < generatorValue p.bits ∧ generatorValue p.bits < p ∧
      ∀ a : ℕ,0 < a → a < p →
        discreteLogValue (discreteLogInput p (generatorValue p.bits) a) < p-1 ∧
          (generatorValue p.bits)^(discreteLogValue (discreteLogInput p (generatorValue p.bits) a))%p=a := by sorry
