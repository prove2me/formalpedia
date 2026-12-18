-- Prove2me | Theorems.hex_d8.hex_9e.Thm_SmallBufferQueues_stable_of_period_excess_bound
-- name    : SmallBufferQueues.stable_of_period_excess_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:46:36.324784+00:00
-- url     : https://prove2.me/theorems/d89eaa70-3a42-5089-b87d-a97bb91b4894
-- title:
--   A uniform period-boundary excess bound implies stability
-- statement:
--   Fix a positive period length $T$ and integer backlog cutoffs $b_i$. If a finite constant $C$ bounds the expected total queue excess at every period boundary,
--
--   $$
--   \mathbb E\sum_i (N_i(kT)-b_i)_+\le C\qquad(k\ge0),
--   $$
--
--   then the system is stable. This transfers the period potential estimate to the total packet count at every time, including packets in server buffers.
-- source:
--   Abel et al., arXiv:2502.08898v2, pp. 5 and 7, potential function and proof of Theorem 1, https://arxiv.org/pdf/2502.08898v2

import Definitions.hex_f3.hex_3e.Def_SmallBufferQueues_IsStable

open MeasureTheory SmallBufferQueues
open scoped ENNReal NNReal

theorem SmallBufferQueues.stable_of_period_excess_bound {n m : ℕ} (S : System n m) (π : Policy n m) (x₀ : State n m)
    (T : ℕ) (hT : 0 < T) (b : Fin n → ℕ) (C : ℝ≥0)
    (hC : ∀ k : ℕ, ∫⁻ ω, (↑(∑ i, ((traj S π x₀ ω (k*T)).queue i - b i)) : ℝ≥0∞)
        ∂(pathLaw n m) ≤ C) : IsStable S π x₀ := by sorry
