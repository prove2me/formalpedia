-- Prove2me | Theorems.hex_64.hex_24.Thm_TCS500_Atlas_TCS0017
-- name    : TCS500.Atlas.TCS0017
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:22.518486+00:00
-- url     : https://prove2.me/theorems/642431db-2521-56c6-9a5c-0d17b94945c7
-- title:
--   KRW formula-size conjecture with constant loss (TCS-0017)
-- statement:
--   Is there an absolute constant $\alpha>0$ such that for every pair of positive integers $n,m$ and every pair of nonconstant total Boolean functions $f:\{0,1\}^n\to\{0,1\}$, $g:\{0,1\}^m\to\{0,1\}$,
--
--
--   $$
--   \operatorname{FS}_{\mathrm{DM}}(g\circ f)\ge\alpha \operatorname{FS}_{\mathrm{DM}}(g)\operatorname{FS}_{\mathrm{DM}}(f)?
--   $$
--
--
--   Here $(g\circ f)(x^{(1)},\ldots,x^{(m)})=g(f(x^{(1)}),\ldots,f(x^{(m)}))$ on $m$ disjoint $n$-bit blocks, and $\operatorname{FS}_{\mathrm{DM}}$ is minimum De Morgan formula leaf size. The constant is chosen before all dimensions and functions.
--
--   This card retains the constant-factor formula-size version displayed as Conjecture 5.13 in the source book. It is stronger than versions permitting a growing multiplicative loss. The original KRW paper formulates a depth-composition question; the card does not identify that question, weakened quantitative versions, and the displayed constant-loss formula statement as equivalent.
--
--   For a positive integer $r$, a total Boolean function is $h:\{0,1\}^r\to\{0,1\}$. Nonconstant means that it takes both values, not that it depends on every input. Use [De Morgan formula leaf size](https://vaclavrozhon.github.io/atlas/definitions.html#formula-size), denoted $\operatorname{FS}_{\mathrm{DM}}(h)$. Formulas are trees of binary AND/OR and unary NOT, with no shared internal values, and must agree with $h$ on every input. This is a positive finite minimum for a nonconstant function. There is no randomness, promise, threshold gate or unbounded fan-in.
--
--   The composed function has exactly $mn$ designated coordinates $x^{(j)}_i$, with $j\in\{1,\ldots,m\}$ and $i\in\{1,\ldots,n\}$. Block coordinates are distinct and unconstrained. The same inner function $f$ is applied to every block, and its outputs, in block order, become the inputs of $g$. The composition symbol here means this block operation, not ordinary composition of two maps with the same domain. Both functions and their composition may be specified by arbitrary finite truth tables, and no uniformity, polynomial-time evaluability, or monotonicity is assumed.
--
--   Since both functions are nonconstant, every Boolean vector supplied to $g$ can be realized by some collection of blocks, and the composition is nonconstant. The usual substitution bound gives $\operatorname{FS}_{\mathrm{DM}}(g\circ f)\le \operatorname{FS}_{\mathrm{DM}}(g)\operatorname{FS}_{\mathrm{DM}}(f)$. The question is whether the ratio to that upper bound is bounded away from zero uniformly over all functions and dimensions. Equivalently, is the infimum of these positive ratios strictly positive? This infimum need not be attained. Restricting $0<\alpha\le1$ is equivalent.
--
--   The negation says that for every positive $\alpha$, some pair and dimensions have ratio smaller than $\alpha$. Thus a single saving relative to exact multiplication, or even failure of one proposed constant, is insufficient to refute the claim. Allowing constant functions with the convention $\operatorname{FS}_{\mathrm{DM}}(h)=0$ would add only trivial inequalities; their exclusion makes the ratio formulation well-defined. Minimum depth, which counts gates along a longest path, is a different measure from the number of leaves.
--
--   Supply a complete mathematically correct Lean-checked proof or refutation of the constant-loss formula-size statement. A positive answer must establish one strictly positive factor for every permitted pair and dimensions. A negative answer must establish ratios arbitrarily close to zero, not merely a finite violation of equality or an unbounded additive saving in formula depth. Bounds for almost all functions, for special inner functions, for monotone formulas, or for a stronger communication search task do not alone prove the all-function claim. A composition inequality with a loss depending on either dimension, even polylogarithmically, is a weaker result unless upgraded to the fixed constant required here.
-- source:
--   TCS-0017, KRW formula-size conjecture with constant loss, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0017. Avi Wigderson Mathematics and Computation (2018 draft), Draft dated 27 March 2018; Conjecture 5.13, Definition 5.12 and footnote 54, printed page 68; Section 5.2, Definition 5.1 and Definition 5.9 fix the De Morgan basis, nonuniform circuit size and formula leaf size. https://www.math.ias.edu/files/mathandcomp.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Circuits.lean (AtlasA.TCS0017).

import Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations

theorem TCS500.Atlas.TCS0017 :
    AtlasA.TCS0017 := by sorry
