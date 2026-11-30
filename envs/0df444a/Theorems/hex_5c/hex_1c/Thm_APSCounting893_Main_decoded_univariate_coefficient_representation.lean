-- Prove2me | Theorems.hex_5c.hex_1c.Thm_APSCounting893_Main_decoded_univariate_coefficient_representation
-- name    : APSCounting893.Main.decoded_univariate_coefficient_representation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:45:00.529864+00:00
-- url     : https://prove2.me/theorems/5c1ca364-5ede-41d2-a41f-b47674b01441
-- title:
--   Uniform CH representations of decoded rational circuit coefficients
-- statement:
--   Interpret a word $z$ as a coefficient query: its first framed word is a decoded circuit/output word $x$, and the remaining bits encode an index $q$. Let $p_x(Z)$ be the Kronecker-substituted integral numerator and let $D(x)$ be the cleared denominator from the shared coefficient-source data. There is one rational representation family $\rho(z)=(a_z,b_z)$ such that
--   $$b_z>0,\qquad \frac{a_z}{b_z}=\frac{[Z^q]p_x}{D(x)}.$$
--   Division by zero on malformed data is interpreted by the field's total division operation. For valid division-free rational circuits, the cleared denominator is positive.
--
--   The ordinary sign, numerator and denominator bit language of $\rho$ belongs to one fixed counting level (18761 in this implementation). There are constants $C,E$, chosen before every query, with
--   $$\operatorname{bits}(|a_z|),\operatorname{bits}(b_z)\le2^{C(|z|+1)^E}.$$
--   The representations may be unreduced. This is the coefficient-recovery stage of the source's gatewise denominator-clearing and Kronecker reduction, including signed coefficients and indices beyond the polynomial degree.
-- source:
--   Derived explicit coefficient-access implementation for Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Section 3.4, PDF/printed p. 15; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. Bounded-depth rational arithmetic follows Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, Lemma 6.1, PDF pp. 44–45, https://arxiv.org/pdf/2602.17904. The level 18761 is an implementation bound, not a numerical level asserted in either source.

import Definitions.hex_eb.hex_96.Def_APSCounting893_Main_CoefficientSourceData
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.decoded_univariate_coefficient_representation :
    ∃ (rho : Word → RationalPair) (C E : ℕ),
      AtCHLevel 18761 (RationalOutputBitLanguage rho) ∧
      (∀ x,0 < (rho x).2) ∧
      (∀ x,(rho x).1.natAbs.bits.length ≤ 2^polyBound C E x.length ∧
        (rho x).2.bits.length ≤ 2^polyBound C E x.length) ∧
      (∀ x,(rho x).value=
        (((decodedPackedPolynomial (unframe x)).coeff (ofBits (dropFrame x)) : ℤ) : ℚ)/
          (decodedIntegerDenominator (unframe x) : ℚ)) := by sorry
