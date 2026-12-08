-- Prove2me | Theorems.hex_82.hex_e3.Thm_TCS500_Atlas_TCS0441
-- name    : TCS500.Atlas.TCS0441
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T18:02:24.890884+00:00
-- url     : https://prove2.me/theorems/82e37013-dae0-5ed6-bd77-aba208bfedd2
-- title:
--   Linear non-redundancy for the BCK predicate (TCS-0441)
-- statement:
--   Let $B=\{(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)\}$. Is there a constant $C$ such that every conjunction of $B$-constraints on $n\ge1$ variables has a subformula of at most $Cn$ of its original constraints with exactly the same satisfying assignments?
--
--   ### Definitions and conventions
--
--   Variables take values in $\{0,1,2\}$. Each constraint $B(x_i,x_j,x_k)$ is evaluated on an ordered triple of variable positions. The accepted tuples are the five permutations of $(0,1,2)$ other than the identity. Repeated variables and repeated constraints are allowed. A subformula is obtained by deleting occurrences while keeping all original variables. Solution sets are compared as sets of assignments on these variables, including for unsatisfiable instances. There are no auxiliary variables, added relations or weights. Equivalently, the question asks whether $\operatorname{NRD}(B,n)=O(n)$, where non-redundancy is the largest possible size of an instance in which each individual constraint has an assignment satisfying all the others and violating that constraint.
--
--   ### Answer criterion
--
--   Give a Lean proof or refutation of the stated uniform linear bound for this one predicate. For a refutation, show that for every constant $C$ there exists an instance for which more than $Cn$ of its constraints are necessary to preserve all satisfying assignments.
-- source:
--   TCS-0441, Linear non-redundancy for the BCK predicate. https://vaclavrozhon.github.io/atlas/#TCS-0441
--   Magnus Wahlström (question contributor) PACS 2024: Workshop on Parameterized Algorithms and Constraint Satisfaction — Open problems 2024 Version dated 7 July 2024; §6, Question 8, pp. 4–5: all languages with O(n) non-redundancy, preserving the full solution set. https://pacs2024.github.io/pacs2024-open-problems.pdf
--   Clément Carbonnel On Redundancy in Constraint Satisfaction Problems 2022 CP 2022, article 11; §2 p. 11:4 defines non-redundancy, including equality of solution sets and finite constraint languages; abstract and maximal-arity characterization also checked. https://doi.org/10.4230/LIPIcs.CP.2022.11
--   Hubie Chen; Bart M. P. Jansen; Astrid Pieterse Best-case and Worst-case Sparsifiability of Boolean CSPs 2020 Algorithmica 82(8), 2200–2242 (2020); preprint first posted 2018; abstract and the ring-based linear sparsification scope checked. https://arxiv.org/abs/1809.06171
--   Joshua Brakensiek; Venkatesan Guruswami; Bart M. P. Jansen; Victor Lagerkvist; Magnus Wahlström The Richness of CSP Non-redundancy 2025 Version 2, 1 December 2025; §2.1, Theorems 1.1 and 1.4, and §8 open questions. Author publication list says FOCS 2026 to appear; used as an author manuscript. https://arxiv.org/abs/2507.07942v2
--   Joshua Brakensiek; Venkatesan Guruswami; Bart M. P. Jansen; Victor Lagerkvist; Magnus Wahlström Super-linear Lower Bounds for CSP Non-Redundancy via Shrinking Instances 2026 Version 1, 18 May 2026; introduction states the unresolved linear/near-linear classification and compares known algebraic sufficient conditions and stronger lower bounds. https://arxiv.org/abs/2605.19055v1
--   Joshua Brakensiek; Venkatesan Guruswami; Aaron Putterman Classification of Non-Redundancy of Boolean Predicates of Arity 4 2026 CP 2026, pp. 8:1–8:24, published 13 July 2026; abstract and introduction: near-complete four-ary Boolean classification with one remaining predicate. https://doi.org/10.4230/LIPIcs.CP.2026.8
--   Joshua Brakensiek; Venkatesan Guruswami Redundancy Is All You Need 2024 November 2024 preprint, §7.1, discusses BCK. https://arxiv.org/html/2411.03451v1#S7.SS1
--   Joshua Brakensiek; David Conlon; Venkatesan Guruswami; Xiaoyu He; Jiaxi Nie; Maya Sankar; Hung-Hsun Hans Yu Upper Bounds for CSP Non-redundancy via Locally Decodable Codes 2026 Theorem 1.1 gives the O(n^{4/3}) BCK bound. The introduction specifies the five permutations and §6 discusses the linear target. https://arxiv.org/html/2610.38664v1

import Definitions.hex_f0.hex_99.Def_TCS500_Target_0441

theorem TCS500.Atlas.TCS0441 :
    TCS500.Full.D.linearBCK := by sorry
