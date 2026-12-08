-- Prove2me | Theorems.hex_a5.hex_7f.Thm_DynPrincipalAgent_HJB_proposition_4_2_shift_barrier
-- name    : DynPrincipalAgent.HJB.proposition_4_2_shift_barrier
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T15:20:07.447854+00:00
-- url     : https://prove2.me/theorems/a57fa751-f149-598f-a500-b048cd265e76
-- title:
--   Proposition 4.2 (ii): (4.21) and $\hat X_s+\delta'>\underline L^\theta_{s+\delta}$ before quitting
-- statement:
--   Let Assumptions 2.2 and 3.1 hold, fix a type $\theta$ and $\delta\ge0$, and set
--   $$
--   \delta'=\Lambda_1\delta+2T\rho(\delta)\qquad\text{(4.19)}.
--   $$
--
--   1. **(4.21).** If $t_0\ge0$, $t_0+\delta\le T$ and $\underline L^\theta_{t_0}<x<\overline L^\theta_{t_0}-\delta'$, then
--   $$
--   x+\delta'\in\big(\underline L^\theta_{t_0+\delta},\ \overline L^\theta_{t_0+\delta}\big).
--   $$
--   2. **Barrier after the shift (p. 25).** Let $X$ be the forward utility (2.14) from $(t,x)$ and $\hat X$ the same process with coefficients shifted in time by $\delta$ (4.23). Assume $s\ge t$, $s+\delta\le T$, $\eta\le C_0$ on $[t,s]$, and both drifts are integrable on $[t,s]$. If the agent has not yet quit at $s$, i.e. $X_s>\underline L^\theta_s$, then
--   $$
--   \hat X_s+\delta'>\underline L^\theta_{s+\delta}.
--   $$
--
--   These are the two barrier facts in Steps 2–3 of the proof of Proposition 4.2 (ii). The first shows that the shifted starting point $x'_\delta=x+\delta'$ is admissible at time $\delta$. The second is the chain $\hat X^x_s+\delta'\ge X^x_s+\delta'-2T\rho(\delta)>\underline L^\theta_s+\Lambda_1\delta\ge\underline L^\theta_{s+\delta}$ for $s<\underline\tau$. It shows that the time-shifted contract (4.25) does not make the agent quit before the original one does.
--
--   **Formalization Note** Part 2 is pathwise, with a fixed continuous version $J$ of $\int Z\,dB$ shared by both processes.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, proof of Proposition 4.2 (ii), (4.19), (4.21), p. 24, and Step 3, p. 25: "Then, by Assumption 3.1 (iii), X̂^x_s + δ′ ≥ X^x_s + δ′ − 2Tρ(δ) > Lθ_s + Λ1δ ≥ Lθ_{s+δ}, for 0 ≤ s < τ".

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
theorem proposition_4_2_shift_barrier {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) (h31 : M.A31) (δ : ℝ) (hδ : 0 ≤ δ) :
    (∀ t0 x : ℝ, 0 ≤ t0 → t0 + δ ≤ M.T → M.Lund θ t0 < x →
        x < M.Lbar θ t0 - (M.Λ₁ * δ + 2 * M.T * M.ρ δ) →
        M.Lund θ (t0 + δ) < x + (M.Λ₁ * δ + 2 * M.T * M.ρ δ) ∧
        x + (M.Λ₁ * δ + 2 * M.T * M.ρ δ) < M.Lbar θ (t0 + δ)) ∧
    (∀ {Ω : Type} (t : ℝ≥0) (x : ℝ) (η Z J : ℝ≥0 → Ω → ℝ) (ω : Ω) (s : ℝ≥0), t ≤ s →
        (s : ℝ) + δ ≤ M.T →
        (∀ r : ℝ≥0, t ≤ r → r ≤ s → η r ω ≤ M.C₀) →
        IntegrableOn (M.drift θ η Z ω) (Icc (t : ℝ) s) →
        IntegrableOn (fun r : ℝ => M.f θ (r + δ) (η r.toNNReal ω) +
          M.H θ (r + δ) (Z r.toNNReal ω)) (Icc (t : ℝ) s) →
        M.Lund θ s < M.fwd θ t x η Z J s ω →
        M.Lund θ (s + δ) < (x - (∫ r in Icc (t : ℝ) s, (M.f θ (r + δ) (η r.toNNReal ω) +
          M.H θ (r + δ) (Z r.toNNReal ω))) + (J s ω - J t ω)) +
          (M.Λ₁ * δ + 2 * M.T * M.ρ δ)) := by sorry
end DynPrincipalAgent.HJB
