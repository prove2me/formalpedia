-- Prove2me | Theorems.hex_7a.hex_40.Thm_TCS500_Atlas_TCS5904
-- name    : TCS500.Atlas.TCS5904
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:12.940205+00:00
-- url     : https://prove2.me/theorems/7a40a437-a76c-512a-a3f5-b364a8f69896
-- title:
--   Equivalence of discounted-sum automata (TCS-5904)
-- statement:
--   Is there a deterministic Turing machine that always halts and decides, given a rational $\lambda$ with $0<\lambda<1$ and two total nondeterministic discounted-sum automata $\mathcal A,\mathcal B$ over the same finite nonempty alphabet $\Sigma$, whether
--
--   $$
--   \forall w\in\Sigma^\omega,\qquad \mathcal A(w)=\mathcal B(w)?
--   $$
--
--    Both automata have rational transition weights and use the same discounted-sum value function $\operatorname{DSum}_{\lambda}$. Their word values are the suprema of their run values. The input factor is arbitrary rational, with no reciprocal-integer restriction.
--
--   Such an automaton is $\mathcal A=(Q,q_0,\Sigma,E,\gamma)$, where $Q$ is a finite nonempty state set, $q_0\in Q$, $E$ is a finite set of transitions with source, target and label in $Q,Q,\Sigma$, and $\gamma:E\to\mathbb Q$ gives their weights. Parallel transitions, including differently weighted transitions with the same endpoints and label, are allowed. Totality means that every pair $(q,a)\in Q\times\Sigma$ has at least one outgoing transition. There are no empty-label transitions, final-state tests, fairness requirements or restrictions on which infinite runs count. For an infinite word $w=a_0a_1\cdots$, a run $\rho=e_0e_1\cdots$ starts at $q_0$, consecutive transitions have matching endpoints, and $e_i$ has label $a_i$. Set
--
--   $$
--   \operatorname{DSum}_{\lambda}(\rho)=\sum_{i=0}^{\infty}\lambda^i\gamma(e_i),\qquad \mathcal A(w)=\sup_{\rho\text{ a run of }\mathcal A\text{ on }w}\operatorname{DSum}_{\lambda}(\rho).
--   $$
--
--    If $W=\max_{e\in E}|\gamma(e)|$, every series converges absolutely and has absolute value at most $W/(1-\lambda)$; totality ensures a nonempty run set, so the supremum is a finite real number. Nondeterministic choices are optimized separately for each complete word. No single online strategy is required to select them. All finite sets and transition tables are explicit, and rational weights and the common multiplier $\lambda$ are encoded as signed binary numerators and positive binary denominators. The deciding machine takes these finite descriptions, not an infinite word as an oracle input. It must answer correctly on every well-formed pair and every allowed factor, without a resource bound. Equality is exact equality of real-valued functions on all infinite words; this yes-or-no decidability question has no approximation tolerance.
--
--   Give a complete Lean-checked proof that one total computable algorithm decides the stated equality for every encoded input, or prove in Lean that no such algorithm exists. A positive result must handle arbitrary rational $\lambda\in(0,1)$, unrestricted finite nondeterminism, signed rational weights and all infinite words under supremum semantics. A result for deterministic or functional automata, reciprocal-integer factors, finite words, or comparison up to a positive tolerance does not settle the full target. A negative result obtained by permitting different discount factors on different transitions does not settle this single-factor problem.
-- source:
--   TCS-5904, Equivalence of discounted-sum automata, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-5904. Boker, Udi; Henzinger, Thomas A.; Mazzocchi, Nicolas; Saraç, N. Ege Safety and Liveness of Quantitative Automata, Explicit open question on PDF page 7 https://doi.org/10.4230/LIPIcs.CONCUR.2023.17. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Graphs.lean (AtlasA.TCS5904).

import Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata

theorem TCS500.Atlas.TCS5904 :
    AtlasA.TCS5904 := by sorry
