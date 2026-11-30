-- Prove2me | Theorems.hex_c4.hex_56.Thm_APSCounting893_Main_uniform_finite_box_polynomial_evaluation
-- name    : APSCounting893.Main.uniform_finite_box_polynomial_evaluation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T22:13:21.109627+00:00
-- url     : https://prove2.me/theorems/c45662a2-7667-5a7d-a217-0b5249a088dd
-- title:
--   Uniform depth-three evaluation from finite-box polynomial coefficients
-- statement:
--   Let the number of variables $n(x)$ and exponent radix $B(x)$ be computable in polynomial time from the binary word $x$. There is one polynomial-time uniform family of constant-free rational formulas, of depth at most three, with the following property.
--
--   For $n(x)\le |x|$, let $p\in\mathbb Q[X_0,\ldots,X_{n(x)-1}]$ have every monomial exponent strictly below $B(x)$. Its coefficient inputs are indexed by $0\le t<B(x)^{n(x)}$, whose base-$B(x)$ digits are
--   $$e_i(t)=\left\lfloor t/B(x)^i\right\rfloor\bmod B(x).$$
--   Give the formula the inputs $v(0\,\operatorname{bits}(t))=[X^{e(t)}]p$ and $v(1\,\operatorname{bits}(i))=z_i$. Then the actual formula output is
--   $$f_x(v)=p(z_0,\ldots,z_{n(x)-1})
--   =\sum_{t<B(x)^{n(x)}}[X^{e(t)}]p\prod_{i<n(x)}z_i^{e_i(t)}.$$
--   Empty-variable and zero-radix cases are included whenever the stated support condition holds.
--
--   The formula uses one sum layer, a product of coefficient and variable-power factors, and one repeated-factor product layer for powers. This is a uniform evaluation component for the source's shifted-system and coefficient-interpolation constructions.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 5.10 and its construction of the constant-depth polynomial-evaluation subcircuit, printed p. 37 (PDF p. 39), and Lemma 3.3, printed p. 20 (PDF p. 22), https://arxiv.org/pdf/2602.17904. The displayed finite-box expansion explicitly implements evaluation from the coefficient inputs used in that construction. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893, Theorem 6.4.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.MvPolynomial.Eval
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_finite_box_polynomial_evaluation (n B : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat) :
    ∃ f : Word → ConstantFreeRationalFormula Word,
      UniformRationalFormulaFamily f ∧ (∀ x,(f x).depth ≤ 3) ∧
      ∀ (x : Word) (p : MvPolynomial (Fin (n x)) ℚ) (z : Fin (n x) → ℚ)
        (v : Word → ℚ),
        n x ≤ x.length →
        (∀ e ∈ p.support,∀ i,e i < B x) →
        (∀ t : Fin (B x^n x),
          v (false::t.val.bits)=p.coeff
            (Finsupp.equivFunOnFinite.symm (fun i=>t.val/B x^i.val%B x))) →
        (∀ i : Fin (n x),v (true::i.val.bits)=z i) →
        (f x).eval v=MvPolynomial.eval z p := by sorry
