-- Prove2me | Theorems.hex_96.hex_e2.Thm_APSCounting893_Main_coefficient_source_bits_in_ch
-- name    : APSCounting893.Main.coefficient_source_bits_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:39:12.372618+00:00
-- url     : https://prove2.me/theorems/96e28d0f-12d2-5132-99cf-0b1f16de0ebd
-- title:
--   One uniform CH source for coefficient recovery and its packing guarantees
-- statement:
--   Let $X(x)$, $D(x)$, $b(x)$, $K(x)$ and $N(x)$ be the integral circuit packing data, and let $p_x$ be the Kronecker-substituted numerator. Let $T$ be the common tagged family
--   $$T(0x)=X(x),\qquad T(10x)=D(x),\qquad T(11x)=2^{b(x)-1}.$$
--   Its bit language belongs to the fixed counting-hierarchy level 984. The functions $K,b,N$ are computable in ordinary polynomial time on their binary encodings. Uniformly over all words,
--   $$\deg p_x<N(x),\qquad D(x)<2^{b(x)-1},$$
--   and, for every $q<N(x)$,
--   $$[Z^q]p_x=\left(\left\lfloor\frac{X(x)}{2^{b(x)q}}\right\rfloor\bmod2^{b(x)}\right)-2^{b(x)-1}.$$
--   These guarantees provide all operands, addresses and size bounds needed to recover rational circuit coefficients from one common oracle. They use the total decoding conventions of the shared data definitions and require no expansion of the circuit outputs.
-- source:
--   Derived explicit gatewise denominator-clearing and Kronecker coefficient-access implementation for Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Section 3.4, PDF/printed p. 15; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The fixed level 984 is an implementation bound from uniform short-residue reconstruction, not a numerical level asserted by the source.

import Definitions.hex_eb.hex_96.Def_APSCounting893_Main_CoefficientSourceData
import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.coefficient_source_bits_in_ch :
    AtCHLevel 984 (NaturalBitLanguage coefficientSourceValue) ∧
    ComputableTidilyInPolyTime kroneckerPackingRadix encBits encNat ∧
    ComputableTidilyInPolyTime kroneckerPackingWidth encBits encNat ∧
    ComputableTidilyInPolyTime kroneckerPackingCount encBits encNat ∧
    (∀ x,(decodedPackedPolynomial x).natDegree < kroneckerPackingCount x) ∧
    (∀ x,decodedIntegerDenominator x < 2^(kroneckerPackingWidth x-1)) ∧
    (∀ x q,q < kroneckerPackingCount x →
      (((decodedPackedInteger x/2^(kroneckerPackingWidth x*q))%2^kroneckerPackingWidth x : ℕ) : ℤ)-
        (2^(kroneckerPackingWidth x-1) : ℤ)=(decodedPackedPolynomial x).coeff q) := by sorry
