-- Prove2me | Theorems.hex_96.hex_23.Thm_APSCounting893_Main_signed_linear_factor_coefficients_with_retained_oracle
-- name    : APSCounting893.Main.signed_linear_factor_coefficients_with_retained_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T22:22:09.441924+00:00
-- url     : https://prove2.me/theorems/9623b03b-f93d-503b-9172-5eeaceadf35c
-- title:
--   Signed linear-factor coefficients retaining an ambient oracle
-- statement:
--   Let $F$ be a natural-valued oracle with full output bit language in $C_jP$ and a common exponential-polynomial bit-length bound. Let $N(x)$, $A(x)$ and $a(x,i)$ be polynomial-time computable binary natural data, with $a(x,i)\le A(x)$ for $i<N(x)$.
--
--   There is a natural dictionary $G$, with full bit language in $C_{j+1069}P$, positive rational-node denominators and a common exponential-polynomial bit-length bound, satisfying
--   $$G(11x)=F(x),\qquad
--   \operatorname{value}_G(w)=[T^k]\prod_{i<N(x_w)}(T-a(x_w,i)),$$
--   where $x_w=\operatorname{unframe}(w)$ and $k=\operatorname{ofBits}(\operatorname{dropFrame}(w))$. The zero-factor case and coefficient indices above the degree are included.
--
--   These actual signed coefficients provide the elementary symmetric expressions appearing in the source's Vandermonde inverse and initial-system constructions, while retaining earlier coefficient data.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 3.5 and its product-coefficient construction, printed p. 21 (PDF p. 23), Lemma 3.6 and its signed elementary-symmetric formula, printed pp. 21–22 (PDF pp. 23–24), and Lemma 5.4, printed pp. 34–35 (PDF pp. 36–37), https://arxiv.org/pdf/2602.17904. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893, Theorem 6.4.

import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.Polynomial.Basic
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.signed_linear_factor_coefficients_with_retained_oracle
    (F N A : Word → ℕ) (a : Word × ℕ → ℕ) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hA : ComputableTidilyInPolyTime A encBits encNat)
    (ha : ComputableTidilyInPolyTime a (encPair encBits encNat) encNat)
    (hBound : ∀ x i,i < N x → a (x,i) ≤ A x) :
    ∃ (G : Word → ℕ) (C E : ℕ),
      AtCHLevel (j+1069) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C E z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (true::true::x)=F x) ∧
      ∀ w,rationalNodeValue G w=
        (∏ i : Fin (N (unframe w)),
          (Polynomial.X-Polynomial.C (a (unframe w,i.val) : ℚ))).coeff
            (ofBits (dropFrame w)) := by sorry
