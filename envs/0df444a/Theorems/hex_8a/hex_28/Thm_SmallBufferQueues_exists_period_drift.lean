-- Prove2me | Theorems.hex_8a.hex_28.Thm_SmallBufferQueues_exists_period_drift
-- name    : SmallBufferQueues.exists_period_drift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:48:33.196794+00:00
-- url     : https://prove2.me/theorems/8a28a4af-ca39-51a9-a738-6737f39ef740
-- title:
--   Negative drift of the period excess potential
-- statement:
--   Under the capacity, measurability, and conditional low-regret hypotheses of Theorem 1, there exist a positive integer period length $T$, nonnegative integer queue cutoffs $b_i$, and positive constants $\alpha,\beta$ such that
--   $$
--   X_k=\sum_i(N_i(kT)-b_i)_+
--   $$
--   is adapted to a filtration and, almost surely on $X_k\ge\beta$, satisfies
--   $$
--   \mathbb E[X_{k+1}-X_k\mid\mathcal F_k]<-\alpha.
--   $$
--
--   This is the drift estimate in the proof of Theorem 1. The integer cutoffs allow rounding the paper’s real cutoffs up or down, with uniformly bounded error in the potential.
-- source:
--   Abel et al., https://arxiv.org/pdf/2502.08898v2, pp. 5–7, proof of Theorem 1, especially last two paragraphs on p. 7.

import Mathlib
import Definitions.hex_f3.hex_3e.Def_SmallBufferQueues_IsStable
import Definitions.hex_d5.hex_2e.Def_SmallBufferQueues_HasLowRegretWHP
open SmallBufferQueues MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem SmallBufferQueues.exists_period_drift {n m : ℕ} (S : System n m) (π : Policy n m) (hπ : π.IsMeasurable)
    (x₀ : State n m) (hcap : ∑ i, S.lam i < (1 / 3) * ∑ j, S.mu j)
    (hlam : ∀ i, S.lam i < 1 / 2) (hreg : ∀ i, HasLowRegretWHP S π x₀ i) :
    ∃ (T : ℕ) (b : Fin n → ℕ) (α β : ℝ) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Noise n m))),
      0 < T ∧ 0 < α ∧ 0 < β ∧
      let X := fun (k : ℕ) (ω : ℕ → Noise n m) =>
        ((∑ i, ((traj S π x₀ ω (k*T)).queue i - b i) : ℕ) : ℝ)
      StronglyAdapted ℱ X ∧
        ∀ k, ∀ᵐ ω ∂(pathLaw n m), β ≤ X k ω →
          ((pathLaw n m)[fun v => X (k+1) v - X k v | ℱ k]) ω < -α := by sorry
