-- Prove2me | Theorems.hex_7a.hex_a0.Thm_TCS500_Atlas_TCS6612
-- name    : TCS500.Atlas.TCS6612
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:55:24.136014+00:00
-- url     : https://prove2.me/theorems/7aa01075-308d-5f2c-be23-31057dc3b204
-- title:
--   VP versus VBP over the complex numbers (TCS-6612)
-- statement:
--   Is $\mathrm{VP}_{\mathbb C}=\mathrm{VBP}_{\mathbb C}$? More explicitly, let $(m_n,f_n)_{n\ge1}$ be any family with integers $m_n\ge0$ and commutative polynomials $f_n\in\mathbb C[x_1,\ldots,x_{m_n}]$. Suppose that some positive integer $a$ satisfies
--
--   $$
--   m_n\le(n+2)^a,\qquad \deg f_n\le(n+2)^a,\qquad c(f_n)\le(n+2)^a\quad\text{for all }n\ge1,
--   $$
--
--    where $c$ is minimum arithmetic-circuit size in the model below. Must there exist a positive integer $b$, depending on the whole family, such that
--
--   $$
--   \operatorname{abp}(f_n)\le(n+2)^b\quad\text{for all }n\ge1?
--   $$
--
--    Computation is exact and nonuniform over the complex field, and the competing branching programs are unrestricted.
--
--   A polynomial is a finite complex linear combination of commutative monomials in the listed variables. Its total degree is the maximum sum of exponents among nonzero monomials, with degree zero assigned to the zero polynomial. An arithmetic circuit is a finite acyclic graph with one designated output. Input gates are labelled by one listed variable or one arbitrary complex constant. Every other gate has two ordered input ports and is labelled by addition or multiplication in the polynomial ring; both ports may refer to the same predecessor, and any predecessor may be reused. There are no division gates. Size is the number of gates plus the number of wires, counting each input port’s wire separately; constant and variable input gates each have unit cost. Intermediate degrees are not separately bounded: the degree hypothesis is on the output polynomial after cancellations. The minimum of this size among circuits computing $f$ is $c(f)$.
--
--   An algebraic branching program (ABP) is a finite directed acyclic multigraph with distinct designated vertices $s,t$, no edges entering $s$, and no edges leaving $t$. Each edge $e$ is labelled by an affine form $\lambda_e=\alpha_{e,0}+\sum_{j=1}^{m}\alpha_{e,j}x_j$, with arbitrary complex coefficients. It computes $\sum_{\pi:s\leadsto t}\prod_{e\in\pi}\lambda_e$, where distinct paths include their edge choices and an empty sum is zero. Its size is
--
--   $$
--   |V|+|E|+\sum_{e\in E}\left(\mathbf1_{\alpha_{e,0}\ne0}+2\bigl|\{j\in[m]:\alpha_{e,j}\ne0\}\bigr|\right).
--   $$
--
--    Here $[m]=\{1,\ldots,m\}$, including the empty set if $m=0$, and $\mathbf1_P$ is one when $P$ holds and zero otherwise. Thus every nonzero scalar coefficient and its variable occurrence are charged; labels are not arbitrary polynomial oracles. There is no width, layering, variable-order, read-once, syntactic multilinearity, symmetry, homogeneity or monotonicity requirement. The minimum size computing $f$ is $\operatorname{abp}(f)$.
--
--   Both minima concern formal polynomial identities, not agreement on finitely many inputs or convergence of coefficients. Sizes count algebraic objects and field elements, not bits encoding complex numbers; coefficients need not have bounded or computable bit descriptions. No algorithm generating a family’s circuits, programs or constants is required. Every polynomial has finite representations in both models. Positive integer exponents in $(n+2)^a$ absorb multiplicative constants and finitely many initial values of any polynomial bound. The families meeting the circuit hypotheses define $\mathrm{VP}_{\mathbb C}$; polynomially many variables and a polynomial ABP bound define $\mathrm{VBP}_{\mathbb C}$. ABP size already bounds output degree, and ABPs have polynomial-size circuit simulations, so only the displayed converse inclusion is at issue.
--
--   Give a complete mathematically correct proof checked in Lean of the displayed inclusion or its negation, with the specified field, polynomial identities, resource accounting and quantifiers. A positive proof establishes a polynomial ABP bound for every family satisfying the circuit and degree hypotheses; it need not produce an efficient uniform converter. A negative proof establishes one family $(m_n,f_n)$ and one fixed positive integer $a$ satisfying all three circuit-side bounds, but such that
--
--   $$
--   \forall b\ge1\ \forall N\ge1\ \exists n\ge N,\quad \operatorname{abp}(f_n)>(n+2)^b.
--   $$
--
--    The lower bound must cover every permitted ABP over $\mathbb C$, including arbitrary constants, reuse of variables and cancellations. There is no required effective generator for a separating family. A lower bound in a restricted ABP model, a family of exponential output degree, or a border-complexity separation does not meet this criterion.
-- source:
--   TCS-6612, VP versus VBP over the complex numbers, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6612. C. S. Bhargav; Prateek Dwivedi; Nitin Saxena A primer on the closure of algebraic complexity classes under factoring, ECCC TR25-083, Revision 1 accepted 12 June 2026; §2 Definition 2.1 and nonuniform families, pp. 9–10; §4.5 Definition 4.10, Lemma 4.11, Definition 4.12 and Theorem 4.13, pp. 30–32; Remark 7.3 p. 53. Only this revision listed on 15 September 2026. https://eccc.weizmann.ac.il/report/2025/083/revision/1/download/. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Algebra.lean (TCS500.Full.D.branchingPrograms).

import Definitions.hex_93.hex_6b.Def_TCS500_D_Analysis

theorem TCS500.Atlas.TCS6612 :
    TCS500.Full.D.branchingPrograms := by sorry
