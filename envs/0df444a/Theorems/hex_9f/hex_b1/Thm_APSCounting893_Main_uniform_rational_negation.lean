-- Prove2me | Theorems.hex_9f.hex_b1.Thm_APSCounting893_Main_uniform_rational_negation
-- name    : APSCounting893.Main.uniform_rational_negation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:06:15.608472+00:00
-- url     : https://prove2.me/theorems/9fb12cbb-d255-55ff-b6c2-b153e4ce254a
-- title:
--   Uniform negation of an implicit rational representation
-- statement:
--   Let $F$ have bit access at counting level $j$ and a uniform exponential binary-length bound. Let sign, magnitude and denominator addresses $s(x),m(x),d(x)$ be computable in ordinary polynomial time, with positive input denominators. Write $r_x=(-1)^{b_x}a_x/d_x$, where $b_x$ is the low sign bit and $a_x,d_x$ are the selected magnitude and denominator. There is one family $G$ with bit access at level $j+2$, another uniform exponential binary-length bound, and
--   $$G(1x)=F(x),\quad M_x=G(00x),\quad q_x=G(010x)<2,\quad D_x=G(011x)>0,$$
--   $$\frac{(-1)^{q_x}M_x}{D_x}=-r_x.$$
--   This unary rational gate flips the selected sign bit, retains magnitude and denominator and preserves earlier values. A sign flag on zero magnitude does not affect the represented value.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, Lemma 6.1 proof, signed-arithmetic gate case, Section 6.1, PDF pp. 44–45, https://arxiv.org/pdf/2602.17904. Unary negation operation supporting the rational arithmetic simulation for APS submission #893, Theorem 6.4.

import Definitions.hex_70.hex_a7.Def_APSCounting893_Main_ImplicitPrimeProducts
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_rational_negation (F : Word → ℕ) (sign magnitude denominator : Word → Word) (j c d : ℕ)
    (hbits : AtCHLevel j (NaturalBitLanguage F))
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hs : ComputableTidilyInPolyTime sign encBits encBits)
    (hm : ComputableTidilyInPolyTime magnitude encBits encBits)
    (hd : ComputableTidilyInPolyTime denominator encBits encBits)
    (hden : ∀ u,0<F (denominator u)) :
    ∃ (G : Word → ℕ) (C E : ℕ),AtCHLevel (j+2) (NaturalBitLanguage G) ∧
      (∀ x,(G x).bits.length ≤ 2^polyBound C E x.length) ∧
      (∀ x,G (true::x)=F x) ∧
      (∀ x,0<G (false::true::true::x) ∧ G (false::true::false::x)<2) ∧
      (∀ x,((-1 : ℚ)^(G (false::true::false::x))*(G (false::false::x) : ℚ))/
          (G (false::true::true::x) : ℚ)=
        -((if (F (sign x)).testBit 0 then -(F (magnitude x) : ℚ) else (F (magnitude x) : ℚ))/
          (F (denominator x) : ℚ))) := by sorry
