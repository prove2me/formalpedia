-- Prove2me | Theorems.hex_5f.hex_59.Thm_TCS500_Atlas_TCS2339
-- name    : TCS500.Atlas.TCS2339
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:06.214326+00:00
-- url     : https://prove2.me/theorems/5f59bcf4-30de-5e40-9bcd-2f69a5b681bd
-- title:
--   Recursive teaching dimension conjecture (TCS-2339)
-- statement:
--   Does there exist a universal real constant $K>0$ such that, for every finite set $X$ and every finite Boolean concept class $\mathcal C\subseteq\{0,1\}^X$,
--
--   $$
--   \operatorname{RTD}(\mathcal C)\leq K\operatorname{VCdim}(\mathcal C)?
--   $$
--
--    Both dimensions are the combinatorial quantities defined below. The constant must be independent of the number of concepts, the domain size and the class itself.
--
--   A concept is a function $h:X\to\{0,1\}$; repeated copies are not distinct concepts. A set $S\subseteq X$ is shattered by $\mathcal C$ if every Boolean labelling of $S$ is the restriction of some member of $\mathcal C$. The VC dimension is the largest size of a shattered set, with value zero for the empty class. For a nonempty subclass $\mathcal D\subseteq\mathcal C$ and $h\in\mathcal D$, put
--
--   $$
--   t(h,\mathcal D)=\min\{|S|:S\subseteq X,\ \forall g\in\mathcal D,\ g|_S=h|_S\Rightarrow g=h\}.
--   $$
--
--    These are labelled teaching examples: the labels are those assigned by $h$. The minimum exists, and for a singleton class it is zero. Set $t_{\min}(\mathcal D)=\min_{h\in\mathcal D}t(h,\mathcal D)$, and define $\operatorname{RTD}(\mathcal C)=\max_{\varnothing\ne\mathcal D\subseteq\mathcal C}t_{\min}(\mathcal D)$, with $\operatorname{RTD}(\varnothing)=0$. Equivalently, repeatedly remove all concepts of minimum teaching-set size from the current class and take the largest such minimum encountered. No computational-efficiency, random-sampling or teacher-algorithm requirement is imposed. Restricting to finite $X$ loses no instance for finite concept classes on an arbitrary domain: retain one domain point for each distinct vector of labels across the class. This preserves both dimensions and yields a finite domain.
--
--   Give a complete Lean-checked proof of the universal linear bound for some finite $K$, or of its negation. A refutation must establish that for every $K>0$ there is a finite class of positive VC dimension with $\operatorname{RTD}(\mathcal C)>K\operatorname{VCdim}(\mathcal C)$; one class with $\operatorname{RTD}>\operatorname{VCdim}$ only rules out constant one. The optimal constant need not be determined. A quadratic upper bound, a result for special concept classes, or a lower bound for one teaching-set construction does not resolve the statement.
-- source:
--   TCS-2339, Recursive teaching dimension conjecture, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-2339. Hans U. Simon Tournaments, Johnson Graphs and NC-Teaching, Definitions 1 and 3, equivalent subclass formula, and Section 6 Open Problem 3. https://proceedings.mlr.press/v201/simon23a.html. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Learning.lean (Atlas500.B.tcs2339).

import Definitions.hex_45.hex_56.Def_TCS500_B_Learning

theorem TCS500.Atlas.TCS2339 :
    Atlas500.B.tcs2339 := by sorry
