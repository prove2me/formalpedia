-- Prove2me | Theorems.hex_74.hex_4f.Thm_DownstreamSwap_finite_loss_forecaster
-- name    : DownstreamSwap.finite_loss_forecaster
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:18:58.416053+00:00
-- url     : https://prove2.me/theorems/744f2568-1506-5898-aa96-a3056d1d422d
-- title:
--   Finite signed-loss forecasting guarantee on a prediction net
-- statement:
--   Fix a nonempty compact convex prediction space $C\subseteq[0,1]^d$, $k\ge1$ actions, and a finite $1/T$-net $P\subseteq C$ for $T\ge2$. For $0<\delta<1$, there exists a forecaster such that against every adversary in $C$, with probability at least $1-\delta$, forecasts belong to $P$, outcomes belong to $C$, and all signed losses satisfy
--   $$
--   \sum_{t=1}^{T}s_{a_t}(y_t-\hat y_t)_{I_{a_t}}
--   \le \min\left\{T,8\sqrt{T\ln(D/\delta)}+1\right\}.
--   $$
--   Here $a_t=\rho(\hat y_t)$ ranges over labels assigned by each realizable partition $\rho$, the signs and coordinate indices can be chosen separately for each label, and $D=(2d)^k|D_k(P)|$ counts the objectives. This is the finite prediction game to which the paper applies online minimax optimization. The deterministic cap $T$ also covers horizons below $\ln D$.
-- source:
--   Rivkin et al., https://arxiv.org/pdf/2606.29533v1, Section 3.4, p. 15, Theorem 6 and its instantiation immediately below, with the deterministic cap from losses in [-1,1].

import Definitions.hex_d5.hex_16.Def_DownstreamSwap_Partitions
import Definitions.hex_dc.hex_19.Def_DownstreamSwap_Protocol

namespace DownstreamSwap

theorem finite_loss_forecaster (d k T : ℕ) [NeZero d] [NeZero k] (hT : 2 ≤ T)
    (C : Set (Fin d → ℝ)) (hC : C.Nonempty) (hc : Convex ℝ C) (hcomp : IsCompact C)
    (hcube : C ⊆ cube d) (P : Finset (Fin d → ℝ)) (hnet : IsLinftyNet C P (1/T))
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ F : Strategy d, IsStrategyIn C F ∧ ∀ A : Strategy d, IsStrategyIn C A →
      law F A T {π | ¬ (∃ hp : ∀ t, (π t).1 ∈ P, (∀ t, (π t).2 ∈ C) ∧
        ∀ ρ ∈ realizablePartitions C P k, ∀ (I : Fin k → Fin d) (s : Fin k → Bool),
        (∑ t, let a := ρ ⟨(π t).1, hp t⟩
              (if s a then (1:ℝ) else -1) * ((π t).2 (I a) - (π t).1 (I a))) ≤
        min (T:ℝ) (8 * Real.sqrt (T * Real.log (((2 * (d:ℝ))^k *
          (realizablePartitions C P k).card) / δ)) + 1))} ≤ ENNReal.ofReal δ := by sorry

end DownstreamSwap
