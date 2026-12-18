-- Prove2me | Theorems.hex_a6.hex_83.Thm_PersuasionStopping_theorem_6
-- name    : PersuasionStopping.theorem_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:18.716734+00:00
-- url     : https://prove2.me/theorems/a68331e6-9db2-5727-a32c-04e9cc1087f0
-- title:
--   Theorem 6 — optimality of dynamic tail-censorship in the central-bank–investor problem (corrected: prior density continuous and positive on [0,1]; threshold θ̲ < 1)
-- statement:
--   Let $r>0$, $\underline\theta\in[0,1)$, and let the prior have a density $\mu$ that is continuous and positive on $[0,1]$, with CDF $M$; $U(m,t)=e^{-rt}\max\{m,1/2\}$, $V(m,t)=(m-\underline\theta)t$. There exist $T^*>0$, $\theta^*\in[1/2,(1+E[\theta\mathbf 1\{\theta<1/2\}])/(1+M(1/2))]$ and thresholds $\alpha$ (nonincreasing) and $\beta$ (nondecreasing), continuous on $[0,T^*]$ with $\alpha\le1/2\le\beta$, satisfying the ODE pair (2) on $(0,T^*)$, $\alpha(T^*)=0$, $\beta(T^*)=1$ and $\beta(0)=\max\{\underline\theta,\theta^*\}$, such that the tail-censorship distribution $g_{\alpha,\beta}$ solves (R1) on every time space $[0,\bar T]$ with $\bar T\ge T^*$.
--
--   Differences from the source:
--   - generalization: terminal conditions α(T̄) = 0, β(T̄) = 1 "for some T̄ > 0" → T* the full-revelation time; optimality on every horizon [0, Tbar], Tbar ≥ T*; reason: specializes to the horizon Tbar = T*; the proof's multipliers are defined for t > T* (Step 4, p. 48); horizons shorter than T* are not covered
--   - reading: "The optimal policy … is a tail-censorship policy" → the tail-censorship distribution g_{α,β} solves (R1) (hence (P), Lemma 6); reason: the proof via Theorem 5 shows optimality, not uniqueness
--   - correction: prior "PDF µ" (no regularity) → µ continuous and positive on [0,1]; reason: (2) divides by µ(α(t)), and the existence step (Lemma 8) uses "µ is still continuous and bounded away from 0" (p. 45); excluded cases: densities that vanish or are discontinuous on [0,1]
--   - reading: θ̲ (the central bank's threshold) unrestricted → θ̲ ∈ [0, 1]; reason: θ̲ separates overheating (θ > θ̲) from contraction (θ < θ̲) in the state space [0,1] (p. 18)
--   - correction: θ̲ ∈ [0, 1] → θ̲ ∈ [0, 1); reason: at θ̲ = 1 (and for every θ̲ ≥ 1) the printed claim is false: β(0) = max{θ̲, θ*} ≥ 1 = β(T̄) with β nondecreasing forces β ≡ 1 on [0, T̄], while (2) gives β′ = (1 − α)/(1/2 − α)·r > 0 wherever α < 1/2, so no T̄ > 0 exists (the optimum is full revelation at t = 0; DISPROOF.md); excluded cases: θ̲ = 1 only
--   - encoding: (2) on the whole interval → (2) on (0, T*) with α(t) < 1/2 there; reason: (2) is singular at α = 1/2 and the proof's Case 2 has α(0) = 1/2; the strict inequality keeps x/0 = 0 from producing spurious solutions
--   - reading: V(m,t) = (m − θ̲)·t → c = 1 in the proof's multipliers Λ = c(β − θ̲)e^{rt}/(rβ); reason: positive scaling of V does not change optimal policies
--   - encoding: g_{α,β} → the law of (θ, t(θ)), t(θ) = inf{t ∈ [0,T*] : α(t) ≤ θ ≤ β(t)}, θ ∼ prior; reason: the state is revealed when it enters [α(t), β(t)] and the investor stops then (p. 19)
-- source:
--   A. Koh, S. Sanguanmoo, W. Zhong, Persuasion and Optimal Stopping, arXiv:2406.12278v4, Theorem 6, p. 19

import Mathlib
import Definitions.hex_f6.hex_37.Def_PersuasionStopping_CentralBank

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace PersuasionStopping

/-- **Theorem 6** (Optimality of tail-censorship; arXiv:2406.12278v4, Theorem 6, p. 19). In the
central-bank–investor problem (`U(m, t) = e^{−rt} max{m, 1/2}`, `V(m, t) = (m − θ̲) t`, prior density
`μ` with CDF `M`), the optimal policy is a tail-censorship policy with thresholds `α` and `β`
satisfying the ODE pair (2) with terminal conditions `α(T*) = 0`, `β(T*) = 1` and initial condition
`β(0) = max{θ̲, θ*}` for some `T* > 0` and
`θ* ∈ [1/2, (1 + E[θ 1{θ < 1/2}])/(1 + M(1/2))]`: its posterior-mean/time distribution `g_{α,β}`
solves (R1) on every time space `[0, Tbar]` with `Tbar ≥ T*`. The threshold is taken in `[0, 1)`:
at `θ̲ = 1` the conditions force `β ≡ 1` on `[0, T*]`, contradicting `β' > 0` in (2), so no `T* > 0`
exists (the optimum is full revelation at `t = 0`). -/
theorem theorem_6 (r θlow : ℝ) (dens : ℝ → ℝ) (hr : 0 < r) (hθ : θlow ∈ Ico (0 : ℝ) 1)
    (hdens : CentralBank.IsRegularDensity dens) :
    ∃ Tstar : ℝ, 0 < Tstar ∧
      ∃ θstar ∈ Icc (1 / 2 : ℝ)
          ((1 + ∫ θ in Iio (1 / 2 : ℝ), θ ∂(CentralBank.priorOf dens)) /
            (1 + CentralBank.cdfOf dens (1 / 2))),
        ∃ α β : ℝ → ℝ, CentralBank.IsODE2Solution dens r Tstar (max θlow θstar) α β ∧
          ∀ Tbar : ℝ, Tstar ≤ Tbar →
            (CentralBank.model Tbar r θlow dens).SolvesR1
              (CentralBank.tailCensor dens α β Tstar) := by sorry

end PersuasionStopping
