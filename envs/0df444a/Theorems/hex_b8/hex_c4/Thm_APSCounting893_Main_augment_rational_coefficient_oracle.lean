-- Prove2me | Theorems.hex_b8.hex_c4.Thm_APSCounting893_Main_augment_rational_coefficient_oracle
-- name    : APSCounting893.Main.augment_rational_coefficient_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:21:38.633996+00:00
-- url     : https://prove2.me/theorems/b8c4bf08-c56e-5de5-9948-7d530d573f94
-- title:
--   Combine a CH coefficient oracle with explicit rational inputs
-- statement:
--   Let $\rho$ be a family of rational representations whose ordinary sign, numerator and denominator bit language belongs to $C_jP$. A formula input is selected by a root word $x$ and a leaf address $i$. Suppose polynomial-time functions choose between an oracle representation $\rho(f(x,i))$ and an explicit signed rational representation encoded by a sign, a natural numerator magnitude and a natural denominator.
--
--   Then the full rational input-bit language of the combined family belongs to one fixed level:
--   $$\operatorname{RationalInputBits}(v)\in C_{j+2}P.$$
--   Malformed bit-query encodings are rejected. The construction uses one query to a tagged oracle; explicit scalar bits are computed directly. No correctness or positivity promise on malformed rational representations is needed for this bit-language closure statement.
--
--   This supplies the uniform interface that mixes succinct circuit coefficient queries with sampled scalar coefficients in the resultant-coefficient evaluation argument.
-- source:
--   Derived uniform oracle-composition step in Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Theorem 6.4 proof, printed/PDF pp. 25–26; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The gate-evaluation argument there supplies input bits through the coefficient oracle and polynomial-time scalar computations; the level shift here is an implementation bound.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.augment_rational_coefficient_oracle {rho : Word → RationalPair} {j : ℕ}
    (hRho : AtCHLevel j (RationalOutputBitLanguage rho))
    (choose : Word × Word → Bool) (f : Word × Word → Word) (r : Word × Word → Bool × (ℕ × ℕ))
    (hc : ComputableTidilyInPolyTime choose (encPair encBits encBits) encBool)
    (hf : ComputableTidilyInPolyTime f (encPair encBits encBits) encBits)
    (hr : ComputableTidilyInPolyTime r (encPair encBits encBits) (encPair encBool (encPair encNat encNat))) :
    AtCHLevel (j+2) (RationalInputBitLanguage (fun x i=>if choose (x,i) then
      (if (r (x,i)).1 then -((r (x,i)).2.1 : ℤ) else ((r (x,i)).2.1 : ℤ),(r (x,i)).2.2)
      else rho (f (x,i)))) := by sorry
