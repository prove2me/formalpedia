-- Prove2me | Theorems.hex_aa.hex_af.Thm_APSCounting893_Main_algebraic_parameter_specialization
-- name    : APSCounting893.Main.algebraic_parameter_specialization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T15:45:26.926165+00:00
-- url     : https://prove2.me/theorems/aaafa838-49fc-59f6-b12a-cba76af50b01
-- title:
--   Weighted algebraic-parameter specialization preserves approximate vanishing
-- statement:
--   Let $g\in\mathbb C[T]$ have positive degree $d$, let $P\in\mathbb C[Y_1,\ldots,Y_n]$ have total degree at most $D$, and let $y=(y_1,\ldots,y_n)$ be a tuple of rational-exponent complex Hahn series. Select a coordinate $j$ and put $z=y_j$ and $\beta=\operatorname{res}(z)$, where the residue is the coefficient at exponent zero.
--
--   Write $v$ for the additive Hahn valuation, with $v(0)=+\infty$. Assume
--   $$
--   v(g(z))>0,\qquad v(P(y))>0,
--   $$
--   and, for every coordinate $i$,
--   $$
--   v\!\left(g(z)y_i^{\,dD}\right)>0.
--   $$
--   Then
--   $$
--   g(\beta)=0,\qquad
--   v\!\left(P(y_1,\ldots,y_{j-1},\beta,y_{j+1},\ldots,y_n)\right)>0.
--   $$
--   No monicity, squarefreeness or finite-ramification hypothesis is imposed. The coordinates other than the selected algebraic parameter may have negative valuation. The weighted hypotheses control the specialization error even for such diverging inputs.
--
--   This is a derived valuation estimate for the coefficient-field specialization step in the APS upper bound. The algorithmic circuit construction and its uniform complexity are separate obligations.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 6.7, p. 27, coefficient-field extension; Theorem 3.11, p. 13, and Proposition 4.5, p. 18, valuation/residue interpretation. The displayed weighted estimate is a derived specialization lemma for that step, proved from polynomial factorization, degree-controlled single-variable specialization and valuation-ring residues. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.algebraic_parameter_specialization {n : ℕ} (g : Polynomial ℂ)
    (hDegreeG : 0 < g.natDegree) (y : Fin n → PuiseuxAmbient) (j : Fin n)
    (p : MvPolynomial (Fin n) ℂ) (D : ℕ) (hDegree : p.totalDegree ≤ D)
    (hG : 0 < (Polynomial.eval₂ HahnSeries.C (y j) g).orderTop)
    (hWeighted : ∀ i,0 <
      ((Polynomial.eval₂ HahnSeries.C (y j) g)*y i^(g.natDegree*D)).orderTop)
    (hValue : 0 < (MvPolynomial.eval₂ HahnSeries.C y p).orderTop) :
    g.eval ((y j).coeff 0)=0 ∧
      0 < (MvPolynomial.eval₂ HahnSeries.C
        (Function.update y j (HahnSeries.C ((y j).coeff 0))) p).orderTop := by sorry
