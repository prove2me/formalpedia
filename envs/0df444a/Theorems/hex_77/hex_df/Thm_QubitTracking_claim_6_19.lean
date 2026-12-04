-- Prove2me | Theorems.hex_77.hex_df.Thm_QubitTracking_claim_6_19
-- name    : QubitTracking.claim_6_19
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T14:15:01.574857+00:00
-- url     : https://prove2.me/theorems/77df9f63-083a-501b-9733-f21fceb21b29
-- title:
--   Claim 6.19 with m_1 >= 1 — the modified multi-stage decision game is won with conditional probability at most 1/2 + negl
-- statement:
--   Let $n(\lambda)\ge\lambda$, $n_e(\lambda)$, $m_1(\lambda)$ be polynomially bounded with $m_1(\lambda)\ge1$ for $\lambda\ge1$, and let $\mathcal A$ be an efficient adversary in the multi-stage decision monogamy-of-entanglement game (Definition 6.1 with $m_0=1$) whose non-abort probability is at least an inverse polynomial. In the modified game of p. 44, the first stage of the middle player is given the stage-0 oracle $\mathcal O^{b'_0}_{T+v}$ for an independent uniform bit $b'_0$, and all later parties are given $\mathcal O^{b_0}_{T+v}$ for a fresh uniform bit $b_0$; the winning condition is unchanged, with respect to $b_0$ and $b_1$. Then there is a negligible $\nu$ such that
--   $$\frac{\Pr[\mathsf{ModifiedMultiStageDecisionMonogamy}(\mathcal A,1^\lambda)=1]}{\Pr[\mathsf{ModifiedMultiStageDecisionMonogamy}(\mathcal A,1^\lambda)\ne\bot]}\le\frac12+\nu(\lambda).$$
--
--   The paper states on p. 46: "The winning probability of any adversary $\mathcal A$ in ModifiedMultiStageDecisionMonogamy is at most $\frac12+\mathsf{negl}$."
--
--   **Formalization Note** The hypothesis $m_1(\lambda)\ge1$ is added: with $m_1=0$ the stage-1 answer is empty, so the second stage of the game asks for nothing. It is asked only for $\lambda\ge1$. The adversary is assumed efficient (`MSEfficient`), as in Lemma 6.16. The game is written out directly: the sample $\omega$ carries $b_0$ and $b_1$, `b'` is $b'_0$, the state at `BeforeSplit` is computed with stage-0 value $b'_0$, and the five later circuits are run with the oracles of $\omega$. The probability of not aborting is that of the original game, since $\mathcal A^0_M$ does not see the stage-0 oracle.
-- source:
--   Bartusek, Huang, Orshansky, Yuen, How To Track Qubits Through Space and Time (Or: Sailing in a Quantum Boat), STOC 2027 submission 60 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/60.pdf), p. 46, Claim 6.19.

import Definitions.hex_76.hex_1b.Def_QubitTracking_MSAdv

set_option autoImplicit false

open Matrix

namespace QubitTracking

open Classical in
theorem claim_6_19 (n ne m1 : ℕ → ℕ) (hn : PPADSIS.SubexpSIS.PolyBounded n)
    (hne : PPADSIS.SubexpSIS.PolyBounded ne) (hm1 : PPADSIS.SubexpSIS.PolyBounded m1)
    (hnl : ∀ l, l ≤ n l) (hm1pos : ∀ l, 1 ≤ l → 1 ≤ m1 l)
    (A : (l : ℕ) → MSAdv (ne l) (n l) 1 (m1 l)) (hA : MSEfficient (m0 := fun _ => 1) A .search)
    (hε' : ∃ p : ℕ → ℕ, PPADSIS.SubexpSIS.PolyBounded p ∧
      ∀ l, (1 : ℝ) ≤ (p l : ℝ) * (A l).notAbortProb .search) :
    ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
      ∀ l,
        (avg fun ω : GSample (ne l) (n l) 1 (m1 l) =>
            avg fun b' : ZMod 2 =>
              let O := gOrc .search ω
              let ψ := (A l).beforeSplit .search
                (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2.1, fun _ => b', ω.2.2.2.2.2.2)
              let χ := (A l).gmat O (A l).g1R *ᵥ ((A l).gmat O (A l).g1L *ᵥ
                ((A l).gmat O ((A l).g2M 1) *ᵥ
                  ((A l).gmat O (A l).g0R *ᵥ ((A l).gmat O (A l).g0L *ᵥ ψ))))
              ∑ f : Bits (Fin (ne l) ⊕ (A l).W),
                if (∀ j, f (Sum.inr ((A l).b0L j)) = ω.2.2.2.2.2.1 j ∧
                      f (Sum.inr ((A l).b0R j)) = ω.2.2.2.2.2.1 j) ∧
                    (∀ j, f (Sum.inr ((A l).b1L j)) = ω.2.2.2.2.2.2 j ∧
                      f (Sum.inr ((A l).b1R j)) = ω.2.2.2.2.2.2 j)
                then Complex.normSq (χ f) else 0) /
          (A l).notAbortProb .search ≤
        1 / 2 + ν l := by sorry

end QubitTracking
