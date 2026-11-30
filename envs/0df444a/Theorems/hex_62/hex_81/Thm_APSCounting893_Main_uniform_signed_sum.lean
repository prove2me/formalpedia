-- Prove2me | Theorems.hex_62.hex_81.Thm_APSCounting893_Main_uniform_signed_sum
-- name    : APSCounting893.Main.uniform_signed_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:38:05.609224+00:00
-- url     : https://prove2.me/theorems/62818aef-18b0-57f6-ad3e-c573cbbb4819
-- title:
--   Uniform sign and magnitude of implicit signed sums
-- statement:
--   Let $F$ have bit access at counting level $j$ and a uniform exponential binary-length bound. Suppose the child count $N(x)$, child addresses $\delta(x,i)$, and sign and magnitude addresses $s(u),m(u)$ are computable in ordinary polynomial time on binary encodings. Write
--   $$Z_x=\sum_{i<N(x)}(-1)^{b_i}a_i,\qquad b_i=\operatorname{bit}_0F(s(\delta(x,i))),\quad a_i=F(m(\delta(x,i))).$$
--   One family $G$ has bit access at level $j+136$, has another uniform exponential binary-length bound, and satisfies
--   $$G(1x)=F(x),\quad G(00x)=|Z_x|,\quad G(01x)=\begin{cases}1&Z_x<0,\\0&Z_x\ge0.\end{cases}$$
--   The stored sign and magnitude satisfy the full integer identity
--   $$Z_x=(-1)^{G(01x)}G(00x).$$
--   The sign is canonical, including when $Z_x=0$. The common oracle retains all earlier values, making this operation suitable for successive rational arithmetic layers. Empty sums are zero.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, Lemma 6.1 proof, addition-gate case, Section 6.1, PDF pp. 44–45, https://arxiv.org/pdf/2602.17904. Signed integer arithmetic implementation for APS submission #893, Theorem 6.4.

import Definitions.hex_70.hex_a7.Def_APSCounting893_Main_ImplicitPrimeProducts
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_signed_sum (F N : Word → ℕ) (child : Word × ℕ → Word)
    (sign magnitude : Word → Word) (j c d : ℕ)
    (hbits : AtCHLevel j (NaturalBitLanguage F))
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hc : ComputableTidilyInPolyTime child (encPair encBits encNat) encBits)
    (hs : ComputableTidilyInPolyTime sign encBits encBits)
    (hm : ComputableTidilyInPolyTime magnitude encBits encBits) :
    ∃ (G : Word → ℕ) (C E : ℕ),AtCHLevel (j+136) (NaturalBitLanguage G) ∧
      (∀ x,(G x).bits.length ≤ 2^polyBound C E x.length) ∧
      (∀ x,G (true::x)=F x) ∧
      (∀ x,G (false::false::x)=(∑ i : Fin (N x),if (F (sign (child (x,i.val)))).testBit 0 then
          -(F (magnitude (child (x,i.val))) : ℤ) else (F (magnitude (child (x,i.val))) : ℤ)).natAbs) ∧
      (∀ x,G (false::true::x)=if (∑ i : Fin (N x),if (F (sign (child (x,i.val)))).testBit 0 then
          -(F (magnitude (child (x,i.val))) : ℤ) else (F (magnitude (child (x,i.val))) : ℤ))<0 then 1 else 0) ∧
      (∀ x,(∑ i : Fin (N x),if (F (sign (child (x,i.val)))).testBit 0 then
          -(F (magnitude (child (x,i.val))) : ℤ) else (F (magnitude (child (x,i.val))) : ℤ))=
        (-1 : ℤ)^(G (false::true::x))*(G (false::false::x) : ℤ)) := by sorry
