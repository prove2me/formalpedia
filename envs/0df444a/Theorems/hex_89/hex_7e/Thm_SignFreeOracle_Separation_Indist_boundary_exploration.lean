-- Prove2me | Theorems.hex_89.hex_7e.Thm_SignFreeOracle_Separation_Indist_boundary_exploration
-- name    : SignFreeOracle.Separation.Indist.boundary_exploration
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:03:21.681935+00:00
-- url     : https://prove2.me/theorems/897ece2a-2dbb-5c3c-b38d-08950b9f3f6c
-- title:
--   Few queries rarely reach the boundary $\partial U$
-- statement:
--   This is the boundary-exploration estimate inside the proof of Theorem 4.4: with few queries, a classical algorithm that starts from a seed set $U$ with known labels almost never queries a boundary vertex of the YES graph.
--
--   Fix an admissible $n$ and a base graph $B$ satisfying the base conditions, and let $G_n$ be the YES graph on $V=[2^m]$, where $m=\mathrm{bits}(n)$. Let $U\subseteq V$ be a seed set with $|U|\le 2^{\lfloor\sqrt n\rfloor}$, and let $\partial U$ be its boundary (Definition 3.10): the base vertices at base distance exactly $\ell_{n,K}+1$ from the closure of $U$. Fix an injective partial labelling $\sigma$ with domain exactly $U$, and let $\pi$ be a uniformly random labelling extending $\sigma$.
--
--   Let $A$ be a randomized algorithm that receives the label set $\pi(U)$ and makes at most $q<2^{\lfloor\sqrt n\rfloor}$ queries to the adjacency-list oracle $O_{G_n,\pi}$. There is $n_0$ such that for all $n\ge n_0$,
--   $$
--   \Pr_{\pi,\,A}\big[\text{some query address } x \text{ of } A \text{ satisfies } \pi^{-1}(x)\in\partial U\big]\ \le\ \tfrac12\, 2^{-n\log_2 n}.
--   $$
--
--   In the source this probability is bounded by $q\cdot 2^{-2n^3\log^2 n}+n|\overline U|\,2^{-2n\log n}$. The first term covers fresh guesses of non-isolated vertices (Lemma 4.2). The second covers exploration from the closure $\overline U$ into one of the at most $n|\overline U|$ attached copies of $\widehat T_{n,K}$ (Proposition 4.1), using Lemma 4.3 for each copy and Lemma 2.8 for $|\overline U|$. Together with the coupling of the YES and NO executions, this estimate gives Theorem 4.4.
--
--   **Formalization Note.** The probability is the uniform average over the extensions of $\sigma$ (`extensionMean`) of the fraction of coin strings whose YES-graph transcript contains a query address in the boundary (`traceProbability`). The constant $\tfrac12$ leaves room for the separate Lemma 4.2 term in Theorem 4.4.
-- source:
--   Hamoudi, Le Borgne, Teganahally Sridhara, Quantum Advantage with Sign-Free Proofs: An Oracle Separation between StoqMA and MA, Section 4, proof of Theorem 4.4 (pp. 14-15), display bounding Pr[A explores a vertex of the boundary]

import Definitions.hex_f2.hex_29.Def_SignFreeOracle_Separation_Family
import Definitions.hex_ff.hex_5c.Def_SignFreeOracle_Separation_Experiments

set_option autoImplicit false

namespace SignFreeOracle.Separation.Indist

open QAlgorithms.Complexity SignFreeOracle.Separation

theorem boundary_exploration : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Admissible n →
    ∀ (NB : ℕ) (B : SimpleGraph (Fin NB)), BaseConditions n NB B →
    ∀ (U : Set (Fin (2 ^ bits n))) (σ : PartialLabel (2 ^ bits n)),
      U.ncard ≤ 2 ^ Nat.sqrt n → (∀ v, (σ.val v).isSome ↔ v ∈ U) →
    ∀ (q : ℕ) (A : RandomQuery (Fin (2 ^ bits n) × ℕ) (Fin (2 ^ bits n))
        (Finset (Fin (2 ^ bits n)))), q < 2 ^ Nat.sqrt n → A.budget q →
      extensionMean σ (fun π => traceProbability A (anyGraphQuery (yesGraph n NB B) π)
        (fixedSeed σ) (fun history => ∃ e ∈ history, π.symm e.1.1 ∈ boundary n NB B U)) ≤
          (2 : ℝ) ^ (-(n : ℝ) * logN n) / 2 := by sorry

end SignFreeOracle.Separation.Indist
