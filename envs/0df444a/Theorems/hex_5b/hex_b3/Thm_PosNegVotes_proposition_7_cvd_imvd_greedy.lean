-- Prove2me | Theorems.hex_5b.hex_b3.Thm_PosNegVotes_proposition_7_cvd_imvd_greedy
-- name    : PosNegVotes.proposition_7_cvd_imvd_greedy
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:30:51.288876+00:00
-- url     : https://prove2.me/theorems/5bb35c7a-9de7-56a5-bcd6-cdf85734e94e
-- title:
--   Proposition 7 — CVD + IMVD sets exist and greedy deletion finds one with at most $(m+1)^2$ rule evaluations
-- statement:
--   For every rule $R$ and every election $E$ there is a set $T \subseteq C$ at which $R$ satisfies CVD and IMVD. Moreover, the greedy algorithm (start from $T = C$; while some $c \in T$ with $c \notin R(E_T)$ keeps CVD at $T \setminus \{c\}$, delete such a $c$) has a run; every run stops after at most $m$ deletions at a set satisfying CVD and IMVD; it evaluates $R$ only on instances $E_{T'}$ (same candidates, voters, $k$ and approvals, disapprovals restricted to $T'$), at most $(m+1)^2$ of them; and the run is determined by these evaluations. Hence the algorithm runs in polynomial time when $R$ is polynomial-time computable.
--
--   Differences from the source:
--   - encoding: “computed by a greedy algorithm in polynomial time, provided R is polynomial-time computable” → oracle bound: every greedy run has at most m deletions, queries R on at most (m+1)² instances E_{T′}, and is the same run for every rule R′ that agrees with R on those instances; reason: the paper gives no cost model or proof; polynomially many oracle calls on polynomial-size instances, with polynomial bookkeeping between them (not formalized), is polynomial time for polynomial-time R
--   - encoding: every rule R (on all elections) → R : Election V C → Finset C with |R(E)| ≤ k, for fixed voter and candidate types; reason: the statement concerns one election E and its restrictions E_T, all with the same types
-- source:
--   Kraiczy, Papasotiropoulos, Pierczyński, Skowron, Proportional Committee Elections with Positive and Negative Votes, arXiv:2503.01985v2, Proposition 7, PDF p. 14

import Mathlib
import Definitions.hex_67.hex_3a.Def_PosNegVotes_VetoDeletion

namespace PosNegVotes

/-- **Proposition 7** (arXiv:2503.01985v2, PDF p. 14): for every rule `R` and every election `E`
there exists a set `T ⊆ C` such that `R` satisfies CVD and IMVD at `T`. Moreover, such a set can
be computed by a greedy algorithm in polynomial time, provided that `R` is polynomial-time
computable.

**Formalization Note** The complexity clause is stated for the greedy algorithm of PDF p. 14
(start from `T = C`; while some `c ∈ T` with `c ∉ R(E_T)` keeps CVD at `T ∖ {c}`, delete it) as an
oracle bound: a run exists; every run (any choice of the deleted candidates) stops after at most
`m` deletions at a set satisfying CVD and IMVD; it evaluates `R` only on the instances `E_{T'}`,
`T' ∈ greedyQueries`, at most `(m + 1)²` of them; and the run is determined by these answers
(any rule `R'` that agrees with `R` on them has the same run). The remaining bookkeeping is
polynomial in `m` and `n` and is not formalized. -/
theorem proposition_7_cvd_imvd_greedy {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] (R : Rule V C) (hR : IsRule R) (E : Election V C) :
    (∃ T : Finset C, SatisfiesCVD R E T ∧ SatisfiesIMVD R E T) ∧
    (∃ (Ts : ℕ → Finset C) (r : ℕ), IsGreedyVetoRun R E Ts r) ∧
    ∀ (Ts : ℕ → Finset C) (r : ℕ), IsGreedyVetoRun R E Ts r →
      r ≤ Fintype.card C ∧ SatisfiesCVD R E (Ts r) ∧ SatisfiesIMVD R E (Ts r) ∧
      (greedyQueries Ts r).card ≤ (Fintype.card C + 1) ^ 2 ∧
      ∀ R' : Rule V C, (∀ T' ∈ greedyQueries Ts r,
          R' (E.restrictVetoes T') = R (E.restrictVetoes T')) → IsGreedyVetoRun R' E Ts r := by sorry

end PosNegVotes
