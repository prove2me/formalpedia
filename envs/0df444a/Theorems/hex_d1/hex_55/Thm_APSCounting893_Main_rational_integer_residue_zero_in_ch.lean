-- Prove2me | Theorems.hex_d1.hex_55.Thm_APSCounting893_Main_rational_integer_residue_zero_in_ch
-- name    : APSCounting893.Main.rational_integer_residue_zero_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T19:51:50.18248+00:00
-- url     : https://prove2.me/theorems/d1559375-910d-56d4-bdc4-9f8e162dc489
-- title:
--   Uniform modular zero testing for integers given by unreduced rational bit oracles
-- statement:
--   Let $\rho(x)=(n_x,d_x)$ be a rational-output family with positive denominators, one fixed Counting Hierarchy oracle for sign and numerator/denominator magnitude bits, and uniform singly exponential bit-length bounds. There is one total language L in the Counting Hierarchy such that, for every input word x, every integer $p\ge2$ supplied in binary, and every integer a satisfying $\rho(x)=a$, one has
--   $$
--   L(\operatorname{pair}(x,\operatorname{bits}(p)))
--   \quad\Longleftrightarrow\quad
--   a=0\text{ in }\mathbb Z/p\mathbb Z.
--   $$
--   No reduction or coprimality condition is imposed on the rational pair: the denominator may itself be divisible by p. The same language and fixed hierarchy level work uniformly for all inputs and moduli. This is the coefficient-vanishing operation used after integer lifting in the finite-field resultant algorithm.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Theorem 6.7, printed pp. 48–49 (PDF pp. 50–51): first divide the numerator by the positive denominator to obtain an integer coefficient, then reduce modulo the characteristic. https://arxiv.org/pdf/2602.17904. The integer-division reduction is Hesse–Allender–Mix Barrington, JCSS 65 (2002), §3, preprint p. 7, https://people.cs.rutgers.edu/~allender/papers/division.pdf. Used in Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Remark 6.7, printed p. 27.

import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Data.ZMod.Basic
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.rational_integer_residue_zero_in_ch (rho : Word → RationalPair) (j c d : ℕ)
    (hBits : AtCHLevel j (RationalOutputBitLanguage rho))
    (hHeight : ∀ x,(rho x).1.natAbs.bits.length≤2^polyBound c d x.length ∧
      (rho x).2.bits.length≤2^polyBound c d x.length)
    (hPositive : ∀ x,0<(rho x).2) :
    ∃ L : Language,InCountingHierarchy L ∧
      ∀ (x : Word) (p : ℕ) (a : ℤ),2≤p → (rho x).value=(a : ℚ) →
        (L (pairWord x p.bits) ↔ (a : ZMod p)=0) := by sorry
