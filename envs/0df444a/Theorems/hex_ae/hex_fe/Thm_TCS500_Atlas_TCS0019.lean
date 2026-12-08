-- Prove2me | Theorems.hex_ae.hex_fe.Thm_TCS500_Atlas_TCS0019
-- name    : TCS500.Atlas.TCS0019
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:24.994588+00:00
-- url     : https://prove2.me/theorems/aefeb4cf-23f5-5203-b87c-a352518cace6
-- title:
--   Polynomial formulas versus linear circuits (TCS-0019)
-- statement:
--   Does there exist a family of total Boolean functions $f_n:\{0,1\}^n\to\{0,1\}$, for integers $n\ge1$, such that
--
--
--   $$
--   \operatorname{CC}_{\mathrm{DM}}(f_n)=O(n)\qquad\text{but}\qquad \operatorname{FS}_{\mathrm{DM}}(f_n)\notin n^{O(1)}?
--   $$
--
--
--   Here $\operatorname{CC}_{\mathrm{DM}}$ is minimum bounded-fan-in De Morgan circuit gate count and $\operatorname{FS}_{\mathrm{DM}}$ is minimum De Morgan formula leaf count. Both are nonuniform and require exact correctness on every input. Precisely, the question asks for one family and a finite constant $C>0$ satisfying $\operatorname{CC}_{\mathrm{DM}}(f_n)\le Cn$ for all $n\ge1$, while
--
--
--   $$
--   \forall k\in\mathbb Z_{\ge1}\ \forall n_0\in\mathbb Z_{\ge1}\ \exists n\ge n_0:\quad \operatorname{FS}_{\mathrm{DM}}(f_n)>n^k.
--   $$
--
--
--   For each fixed exponent $k$, the violation may occur along its own unbounded sequence of lengths.
--
--   Use the shared [Boolean circuit](https://vaclavrozhon.github.io/atlas/definitions.html#boolean-circuits) and [formula leaf-size](https://vaclavrozhon.github.io/atlas/definitions.html#formula-size) conventions. For the same total single-output function $f_n$, $\operatorname{CC}_{\mathrm{DM}}(f_n)$ counts the minimum number of binary AND/OR and unary NOT gates; inputs, constants and wires are free. Fan-out and depth are unrestricted. The quantity $\operatorname{FS}_{\mathrm{DM}}(f_n)$ counts the minimum number of variable-leaf occurrences in a formula tree; constants are free, so constant functions have size zero and a literal has size one. Exact correctness is required on every input, and neither quantity imposes a uniform generator.
--
--   The sequence of functions, and the optimal circuits and formulas at different lengths, need not have an efficiently computable description. In particular this card does not impose an extra polynomial-time evaluator or uniform circuit-generation algorithm on the family. The source's conjecture is stated using its nonuniform size measures. A family with such extra uniformity would also qualify if it has the required sizes.
--
--   The same constant $C$ bounds circuit size at every length. Allowing finitely many exceptions would be equivalent, since increasing $C$ absorbs them. The formula condition is equivalent to saying that there do not exist constants $D>0$, integer $k\ge1$ and onset $n_0$ with $\operatorname{FS}_{\mathrm{DM}}(f_n)\le Dn^k$ for all $n\ge n_0$. Thus arbitrarily large violating lengths may depend on the polynomial exponent; the family itself may not. The target asserts no particular exponential or quasipolynomial lower-bound rate.
--
--   The two minima compare computations of the same single-output function. Linear circuit size does not bound circuit depth by a logarithm. A size separation using unbounded-fan-in threshold gates, only monotone formulas, or a growing number of outputs is a different statement.
--
--   The existence claim is equivalent to $\mathrm{NC}^{1}\subsetneq\mathrm{P/poly}$ for nonuniform Boolean circuit families. Here $\mathrm{P/poly}$ means $\operatorname{CC}_{\mathrm{DM}}(f_n)\le a(n+1)^b$ for some fixed positive integers $a,b$, and $\mathrm{NC}^{1}$ means a family of binary De Morgan circuits of depth at most $d\lceil\log_2(n+2)\rceil$ for one constant $d$; such circuits can be taken polynomial in size. No uniform generation is required in either class. Polynomial-size formulas and logarithmic-depth circuits are equivalent by formula balancing and expansion of a bounded-depth circuit into a tree.
--
--   The restriction to linear circuit size does not change this family-existence question. A separating polynomial-size family can be regarded, at lengths $N_n=a(n+1)^b$, as a function of $N_n$ variables that ignores the extra variables; at other lengths set the function to a constant. The circuit bound becomes linear, whereas a polynomial formula bound in $N_n$ would give a polynomial formula bound in $n$. This is a comparison of nonuniform families and retains the arbitrarily-large-length quantifiers. Conversely, a linear-size family is already in $\mathrm{P/poly}$. Thus an answer to the equality question has the opposite Boolean polarity from the separation question in this card.
--
--   Give a complete mathematically correct Lean-checked proof or refutation of the displayed family-existence claim. A positive answer must specify or mathematically establish the existence of one family satisfying both the single linear circuit bound and failure of every polynomial formula bound. A nonconstructive family can qualify; no efficient generator is part of the target. A negative answer must show that every family with a uniform linear circuit-size constant has some polynomial formula-size bound, whose exponent and coefficient may depend on that family. Proving only one fixed polynomial separation, even with a large exponent, or refuting one candidate family does not settle the question.
-- source:
--   TCS-0019, Polynomial formulas versus linear circuits, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0019. Avi Wigderson Mathematics and Computation (2018 draft), Draft dated 27 March 2018; Conjecture 5.11 and Theorem 5.10, printed page 68; Section 5.2, Definition 5.1 and Definition 5.9 fix the De Morgan basis, nonuniform circuit size and formula leaf size. https://www.math.ias.edu/files/mathandcomp.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Circuits.lean (AtlasA.TCS0019).

import Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations

theorem TCS500.Atlas.TCS0019 :
    AtlasA.TCS0019 := by sorry
