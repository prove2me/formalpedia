-- Prove2me | Theorems.hex_63.hex_d8.Thm_TCS500_Atlas_TCS7286
-- name    : TCS500.Atlas.TCS7286
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:50:05.522715+00:00
-- url     : https://prove2.me/theorems/63d83885-4cab-5cb6-a312-79cc32b5655c
-- title:
--   CLS versus FP (TCS-7286)
-- statement:
--   Is $\mathrm{CLS}\subseteq\mathrm{FP}$? Equivalently, does a uniform deterministic polynomial-time algorithm solve the following Either-Solution problem: given an End-of-Line instance and an independent Localopt instance, return a valid solution of at least one of them?
--
--   Every circuit is an explicitly encoded acyclic Boolean circuit with fan-in-two $\mathrm{AND}/\mathrm{OR}, \mathrm{NOT}$, constants, listed wires and ordered input/output nodes. An End-of-Line instance consists of $S,P:\{0,1\}^{n}\to \{0,1\}^{n}, n\ge 1$, satisfying $P(0^{n})=0^{n}$ and $S(0^{n})\ne 0^{n}$. An accepted output is a bit string $v\in \{0,1\}^{n}$ with $P(S(v))\ne v$, or with both $v\ne 0^{n}$ and $S(P(v))\ne v$. In particular $v=0^{n}$ is permitted only for the first condition. A Localopt instance consists of $T:\{0,1\}^{m}\to \{0,1\}^{m}$ and $V:\{0,1\}^{m}\to \{0,1\}^{r}$, with $m,r\ge 1$. Treat V’s output as an unsigned binary integer; an accepted local-search output is w with $V(T(w))\ge V(w)$. The joint instance contains both independent sets of circuits; n,m,r may differ. A solution is a tag selecting one instance and a string meeting that instance’s condition. On malformed encodings or failure of the two easily checkable End-of-Line conditions, output INVALID; on a valid joint instance INVALID is forbidden. The algorithm must halt within one fixed polynomial in the combined encoded length, including all circuit input/output nodes. It receives no advice, randomness or oracle. Total NP search problems are polynomially bounded input-output relations with polynomial-time verifiable outputs and at least one output for each input. A reduction maps an input to an instance and transforms every valid answer back to a valid original answer, using deterministic polynomial time for both maps. PPAD and PLS are the classes reducing to End-of-Line and Localopt respectively. The source proves that the either-solution problem is complete for their intersection and that CLS=PPAD∩PLS. These equalities give the stated equivalent discrete formulation of $\mathrm{CLS}\subseteq\mathrm{FP}$; no new smoothness or numerical promise is introduced.
--
--   Give a complete Lean-checked proof that one uniform deterministic algorithm always returns a permitted answer within a fixed polynomial in the combined input bit length, or prove that no such algorithm exists. Solving both component instances is not required. A restricted-circuit algorithm, a randomized algorithm alone, or a conditional hardness implication does not establish either unconditional answer to $\mathrm{CLS}\subseteq\mathrm{FP}$.
-- source:
--   TCS-7286, CLS versus FP, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7286. John Fearnley; Paul W. Goldberg; Alexandros Hollender; Rahul Savani The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, Section 3.1: Definitions 1 and 2 (End-of-Line and Localopt), Proposition 3.1 (Either-Solution completeness), and the main CLS = PPAD ∩ PLS theorem; locally saved full version, printed pp. 13–14 for the discrete definitions. https://arxiv.org/abs/2011.01929. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Oracles.lean (Atlas500.B.tcs7286).

import Definitions.hex_b0.hex_77.Def_TCS500_B_Numerical

theorem TCS500.Atlas.TCS7286 :
    Atlas500.B.tcs7286 := by sorry
