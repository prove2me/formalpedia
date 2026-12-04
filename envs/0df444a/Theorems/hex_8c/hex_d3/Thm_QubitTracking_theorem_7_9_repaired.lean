-- Prove2me | Theorems.hex_8c.hex_d3.Thm_QubitTracking_theorem_7_9_repaired
-- name    : QubitTracking.theorem_7_9_repaired
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T17:07:41.556051+00:00
-- url     : https://prove2.me/theorems/8cd3123e-2a97-58a1-9e0b-a9cda4e4fbef
-- title:
--   Theorem 7.9 (repaired) — an efficient extractor of n EPR pairs from the multi-stage independent monogamy game, up to a negligible error
-- statement:
--   Let $n(\lambda)\ge\lambda$ and $m(\lambda)\ge\lambda$ be polynomially bounded. There are an efficient extractor $\mathcal E$, with access to the secret key and the register $\mathbf M$ and black-box access to $\mathcal A^1_M$, and a constant $C>0$, such that the following holds. Let $\mathcal A$ be an efficient adversary in the multi-stage independent monogamy-of-entanglement game of Definition 7.8 which does not abort with at least inverse polynomial probability, and let $\varepsilon(\lambda)$ be its probability of losing conditioned on not aborting. Then there is a negligible function $\nu$ such that for every $\lambda$
--   $$\mathbb E\big[\langle\mathrm{EPR}|^{\otimes n}\,\mathcal E\,\rho_{\mathbf M}\,\mathcal E^\dagger\,|\mathrm{EPR}\rangle^{\otimes n}\ \big|\ \mathcal A^0_M\text{ does not abort}\big]\ \ge\ 1-C\,\varepsilon^{1/4}-\nu(\lambda).$$
--
--   **Difference from the printed theorem.** The paper states the bound $1-O(\varepsilon^{1/4})$ with no negligible term, and that statement is false ([QubitTracking.theorem_7_9](p2m:theorem/7bdef4df-87b9-4181-b462-37a8ed9eb6a1) is disproved): an adversary that post-selects at one security parameter has $\varepsilon=0$ while the anchor is only classically correlated with what it holds. The negligible term is the one carried by Lemma 7.1, on which the paper's proof of Theorem 7.9 rests.
--
--   **Formalization Note** The model of adversaries and extractors is that of Lemma 7.1 (`MSAdv`, `BBExt`, `BBEfficient`). Definition 7.8 says the challenger gives $\theta_0$ "to $\mathcal A^0_M$" and $\theta_1$ "to $\mathcal A^1_M$" after those parties have acted; this is read, as in the reduction proving Theorem 8.4, as $\theta_0$ given to $\mathcal A^1_M$ and $\theta_1$ to $\mathcal A^2_M$. The EPR pairs pair the anchor with the output register $\mathbf X$. The constant $C$ is fixed together with the extractor, before the adversary; the function $\nu$ may depend on the adversary and takes any nonnegative value at small $\lambda$, so no threshold on $\lambda$ is needed.
-- source:
--   Bartusek, Huang, Orshansky, Yuen, How To Track Qubits Through Space and Time (Or: Sailing in a Quantum Boat), STOC 2027 submission 60 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/60.pdf), p. 55, Theorem 7.9, with a negligible term added to the bound.

import Definitions.hex_76.hex_1b.Def_QubitTracking_MSAdv

set_option autoImplicit false

namespace QubitTracking

theorem theorem_7_9_repaired (n m : ℕ → ℕ) (hn : PPADSIS.SubexpSIS.PolyBounded n)
    (hm : PPADSIS.SubexpSIS.PolyBounded m) (hnl : ∀ l, l ≤ n l ∧ l ≤ m l) :
    ∃ E : (l : ℕ) → BBExt (n l) (n l) (m l) (m l) (n l), BBEfficient E ∧
      ∃ C : ℝ, 0 < C ∧
        ∀ A : (l : ℕ) → MSAdv (n l) (n l) (m l) (m l), MSEfficient A .indep →
          (∃ p : ℕ → ℕ, PPADSIS.SubexpSIS.PolyBounded p ∧
            ∀ l, (1 : ℝ) ≤ (p l : ℝ) * (A l).notAbortProb .indep) →
          ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
            ∀ l, 1 - C * ((A l).lossGivenNotAbort .indep) ^ (1 / 4 : ℝ) - ν l ≤
              (E l).eprSucc (A l) .indep := by sorry

end QubitTracking
