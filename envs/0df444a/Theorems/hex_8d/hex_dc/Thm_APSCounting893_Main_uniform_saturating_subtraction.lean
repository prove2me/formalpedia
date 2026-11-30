-- Prove2me | Theorems.hex_8d.hex_dc.Thm_APSCounting893_Main_uniform_saturating_subtraction
-- name    : APSCounting893.Main.uniform_saturating_subtraction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:17:43.945348+00:00
-- url     : https://prove2.me/theorems/8ddcdef7-a4fe-5182-ace0-af262245fa0d
-- title:
--   Uniform saturated subtraction of bounded implicit integers
-- statement:
--   Let $F$ be a natural-valued family with bit access at counting level $j$. Let the source addresses $\lambda(x)$, $\rho(x)$ and the binary representation of a width $w(x)$ be computable in ordinary polynomial time. Assume
--   $$F(\lambda(x))<2^{w(x)},\qquad F(\rho(x))<2^{w(x)}$$
--   for every word $x$. Then one family $G$ satisfies
--   $$G(1x)=F(x),\qquad G(0x)=\max\{F(\lambda(x))-F(\rho(x)),0\},$$
--   and has bit access at level $j+67$.
--
--   The width is permitted to have exponential numerical value. Saturation gives a total nonnegative-integer arithmetic operation, including inputs with the second value larger than the first. Retaining all earlier values makes the result available in subsequent uniform arithmetic layers.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, Lemma 6.1 proof, Section 6.1, PDF pp. 44–45, https://arxiv.org/pdf/2602.17904. Comparison and fixed-width arithmetic implementation of signed numerator operations for APS submission #893, Theorem 6.4.

import Definitions.hex_18.hex_3f.Def_APSCounting893_Main_ImplicitCountingArithmetic
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_saturating_subtraction (F : Word → ℕ) (j : ℕ)
    (hF : AtCHLevel j (NaturalBitLanguage F)) (left right : Word → Word) (width : Word → ℕ)
    (hL : ComputableTidilyInPolyTime left encBits encBits)
    (hR : ComputableTidilyInPolyTime right encBits encBits)
    (hW : ComputableTidilyInPolyTime width encBits encNat)
    (hbound : ∀ x,F (left x)<2^width x ∧ F (right x)<2^width x) :
    ∃ G : Word → ℕ,AtCHLevel (j+67) (NaturalBitLanguage G) ∧
      (∀ x,G (true::x)=F x) ∧ (∀ x,G (false::x)=F (left x)-F (right x)) := by sorry
