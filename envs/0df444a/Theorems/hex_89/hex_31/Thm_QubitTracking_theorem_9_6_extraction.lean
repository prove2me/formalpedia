-- Prove2me | Theorems.hex_89.hex_31.Thm_QubitTracking_theorem_9_6_extraction
-- name    : QubitTracking.theorem_9_6_extraction
-- status  : Disproved
-- author  : @dbenbenn
-- created : 2026-12-03T12:19:47.42915+00:00
-- url     : https://prove2.me/theorems/89319ce9-371f-5679-881e-15c5cfd5db4f
-- title:
--   Theorem 9.6 (extraction soundness part) — trajectory verification extracts EPR pairs along the trajectory
-- statement:
--   There is a universal constant $C > 0$ such that the following holds. Let $n(\lambda), m(\lambda), \Delta(\lambda), \gamma(\lambda)$ satisfy the parameter conditions of Construction 9.5 (`Params95`), let $L : [0,\tau] \to [-1,1]$ be a valid trajectory (`ValidTrajectory`: $\tau \ge 0$, $L$ is $1$-Lipschitz), and let $P^*$ be a QPT prover family for the trajectory verification protocol of Construction 9.5 (schedule `sched95`) with acceptance probability $\eta(\lambda)$ (`accProb95`). If $\eta(\lambda) \ge 1/p(\lambda)$ for all $\lambda$, with $p$ polynomially bounded, then there is a negligible $\nu$ such that for every $\lambda$ and every time $t \in [0,\tau]$ there is a local extractor on the spacetime region $\mathrm{register}[[L(t)-\Delta, L(t)+\Delta] @ t]$ that succeeds with probability at least $\eta(\lambda)$ and, conditioned on success, produces a state with the anchor register of fidelity at least
--   $$1 - C\left(\frac{\log(1/\eta(\lambda))}{\gamma(\lambda)}\right)^{1/4} - \nu(\lambda)$$
--   with $n(\lambda)$ EPR pairs (`ExtractsAt95`). The logarithm is natural.
--
--   This is, verbatim, the second conjunct (extraction soundness) of the mission's `QubitTracking.theorem_9_6`; the completeness clause and the "in particular" clause of that statement are not part of it. The paper states on p. 66: "Construction 9.5 is a trajectory verification scheme for the state $\sigma = |\mathsf{EPR}\rangle\langle\mathsf{EPR}|^{\otimes n}$ in the classical oracle model with 1-Completeness and $(\beta, \beta', \Delta)$-Extraction Soundness where $\beta(\lambda,\eta) = 1 - O((\log(1/\eta)/\gamma)^{1/4}) - \mathrm{negl}(\lambda)$, $\beta'(\lambda,\eta) = \eta(\lambda)$."
-- source:
--   Bartusek, Huang, Orshansky, Yuen, How To Track Qubits Through Space and Time (Or: Sailing in a Quantum Boat), STOC 2027 submission 60 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/60.pdf), p. 66-68, Theorem 9.6 (extraction soundness part).

import Definitions.hex_d3.hex_be.Def_QubitTracking_sched95

set_option autoImplicit false

namespace QubitTracking

theorem theorem_9_6_extraction :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n m : ℕ → ℕ) (Δ : ℕ → ℝ) (γ : ℕ → ℕ), Params95 n m Δ γ →
        ∀ (L : ℝ → ℝ) (τ : ℝ), ValidTrajectory L τ →
          ∀ P : (l : ℕ) → Prover95 (n l) (m l) l (sched95 L τ (Δ l) (γ l)), IsQPT P →
            ∀ p : ℕ → ℕ, PPADSIS.SubexpSIS.PolyBounded p →
              (∀ l, (1 : ℝ) ≤ (p l : ℝ) * accProb95 (P l)) →
                ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
                  ∀ l, ∀ t ∈ Set.Icc 0 τ,
                    ExtractsAt95 (P l) L (Δ l) t (accProb95 (P l))
                      (1 - C * (Real.log (1 / accProb95 (P l)) / (γ l : ℝ)) ^ (1 / 4 : ℝ)
                        - ν l) := by sorry

end QubitTracking
