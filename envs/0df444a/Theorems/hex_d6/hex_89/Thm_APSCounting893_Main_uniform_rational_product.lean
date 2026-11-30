-- Prove2me | Theorems.hex_d6.hex_89.Thm_APSCounting893_Main_uniform_rational_product
-- name    : APSCounting893.Main.uniform_rational_product
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:41:11.702127+00:00
-- url     : https://prove2.me/theorems/d689941c-98ee-5f52-ad83-63ed15038c12
-- title:
--   Uniform implicit rational multiplication with positive denominators
-- statement:
--   Let $F$ have bit access at counting level $j$ and a uniform exponential binary-length bound. Let the child count $N(x)$, child addresses $\delta(x,i)$ and sign, magnitude and denominator addresses $s(u),m(u),d(u)$ be computable in ordinary polynomial time on binary encodings. Assume every denominator $F(d(u))$ is positive, and write
--   $$r_i=\frac{(-1)^{b_i}a_i}{d_i},\qquad b_i=\operatorname{bit}_0F(s(\delta(x,i))),\quad a_i=F(m(\delta(x,i))),\quad d_i=F(d(\delta(x,i))).$$
--   There is one family $G$, with bit access at level $j+2156$ and another uniform exponential binary-length bound, storing earlier values and a rational product representation:
--   $$G(1x)=F(x),\quad M_x=G(00x),\quad q_x=G(010x)<2,\quad D_x=G(011x)>0,$$
--   $$\frac{(-1)^{q_x}M_x}{D_x}=\prod_{i<N(x)}r_i.$$
--   The numerator and denominator need not be reduced. A sign flag on zero magnitude is harmless. Empty products represent one. This is the product-gate step in a uniform arithmetic-to-Boolean simulation.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, Lemma 6.1 proof, product-gate case, Section 6.1, PDF pp. 44–45, https://arxiv.org/pdf/2602.17904. Rational product interface for APS submission #893, Theorem 6.4.

import Definitions.hex_70.hex_a7.Def_APSCounting893_Main_ImplicitPrimeProducts
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_rational_product (F N : Word → ℕ) (child : Word × ℕ → Word)
    (sign magnitude denominator : Word → Word) (j c d : ℕ)
    (hbits : AtCHLevel j (NaturalBitLanguage F))
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hc : ComputableTidilyInPolyTime child (encPair encBits encNat) encBits)
    (hs : ComputableTidilyInPolyTime sign encBits encBits)
    (hm : ComputableTidilyInPolyTime magnitude encBits encBits)
    (hd : ComputableTidilyInPolyTime denominator encBits encBits)
    (hden : ∀ u,0<F (denominator u)) :
    ∃ (G : Word → ℕ) (C E : ℕ),AtCHLevel (j+2156) (NaturalBitLanguage G) ∧
      (∀ x,(G x).bits.length ≤ 2^polyBound C E x.length) ∧
      (∀ x,G (true::x)=F x) ∧
      (∀ x,0<G (false::true::true::x) ∧ G (false::true::false::x)<2) ∧
      (∀ x,((-1 : ℚ)^(G (false::true::false::x))*(G (false::false::x) : ℚ))/
          (G (false::true::true::x) : ℚ)=
        ∏ i : Fin (N x),(if (F (sign (child (x,i.val)))).testBit 0 then
          -(F (magnitude (child (x,i.val))) : ℚ) else (F (magnitude (child (x,i.val))) : ℚ))/
          (F (denominator (child (x,i.val))) : ℚ)) := by sorry
