-- Prove2me | Theorems.hex_69.hex_14.Thm_APSCounting893_Main_native_weighted_integer_residue_zero_in_ch
-- name    : APSCounting893.Main.native_weighted_integer_residue_zero_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T21:13:43.744192+00:00
-- url     : https://prove2.me/theorems/6914ffd7-251e-5bd4-819c-6d96e3def876
-- title:
--   Uniform CH modular zero tests for implicitly accessed weighted integer sums
-- statement:
--   Suppose $\rho$ gives rational numbers by possibly unreduced numerator–denominator pairs, with positive denominators, a single Counting Hierarchy bit language and an exponential bound on both coordinate bitlengths. Let the number of terms, nonnegative integer weights, coefficient addresses and indexed child addresses all be computable by uniform finite polynomial-time binary machines.
--
--   There is one total language $L$ in the Counting Hierarchy such that, whenever
--   $$
--   \sum_{i=0}^{N(x)-1} W(u_i)\rho(s(u_i))=a\in\mathbb Z,
--   \qquad u_i=\operatorname{child}(x,i),
--   $$
--   then for every binary modulus $p\ge2$,
--   $$
--   L(\operatorname{pair}(x,\operatorname{bits}(p)))
--   \iff a=0\text{ in }\mathbb Z/p\mathbb Z.
--   $$
--
--   The term count may have exponential value, provided its binary representation is computed in polynomial time. No denominator is required to be coprime to $p$. This supplies the modular vanishing test for linear coefficient combinations used when reducing an implicitly represented polynomial modulo a finite-field defining polynomial.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Theorem 6.7, printed pp. 48–49 (PDF pp. 50–51), https://arxiv.org/pdf/2602.17904: recover integer coefficients from their rational representations before reduction in positive characteristic; polynomial reduction in a power-basis representation uses integer weighted coefficient sums. Used by Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This isolates the weighted-sum modular-zero computation, rather than the full APS decision theorem.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.native_weighted_integer_residue_zero_in_ch
    (rho:Word → RationalPair) (j c d:ℕ)
    (hBits:AtCHLevel j (RationalOutputBitLanguage rho))
    (hHeight:∀x,(rho x).1.natAbs.bits.length≤2^polyBound c d x.length ∧
      (rho x).2.bits.length≤2^polyBound c d x.length)
    (hPositive:∀x,0 < (rho x).2)
    (N W:Word → ℕ) (source:Word → Word) (child:Word × ℕ → Word)
    (hN:ComputableTidilyInPolyTime N encBits encNat)
    (hW:ComputableTidilyInPolyTime W encBits encNat)
    (hSource:ComputableTidilyInPolyTime source encBits encBits)
    (hChild:ComputableTidilyInPolyTime child (encPair encBits encNat) encBits) :
    ∃L:Language,InCountingHierarchy L ∧
      ∀(x:Word) (p:ℕ) (a:ℤ),2≤p →
        (∑i:Fin (N x),(W (child (x,i.val)):ℚ)*(rho (source (child (x,i.val)))).value)=(a:ℚ) →
        (L (pairWord x p.bits) ↔ (a:ZMod p)=0) := by sorry
