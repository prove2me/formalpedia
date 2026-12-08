-- Prove2me | Theorems.hex_6a.hex_aa.Thm_DynPrincipalAgent_HJB_lemma_4_7_upper_inclusion
-- name    : DynPrincipalAgent.HJB.lemma_4_7_upper_inclusion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T16:23:27.206948+00:00
-- url     : https://prove2.me/theorems/6aaa3e14-3c22-5539-97d8-be306258bc60
-- title:
--   Lemma 4.7: reaching $\overline L^\theta$ within $\delta$ forces $B^{\theta,1}_s-B^{\theta,1}_t\ge 1/\Lambda_0-C\delta$
-- statement:
--   Let Assumptions 2.2 and 3.1 hold, fix a type $\theta$, and let $x\le\underline L^\theta_t+\delta$ with $t+\delta\le T$. For the contract $(\eta,Z)\equiv(C_0,1)$, let $J$ be any path playing the role of $\int Z\,dB=B$. The agent's forward utility is
--   $$
--   X_s=x-\int_t^s\big[f(\theta;r,C_0)+H(\theta;r,1)\big]dr+J_s-J_t .
--   $$
--   If $X_s\ge\overline L^\theta_s$ for some $s\in[t,t+\delta]$, then the Girsanov Brownian increment satisfies
--   $$
--   B^{\theta,1}_s-B^{\theta,1}_t:=(J_s-J_t)-\int_t^sI^h(\theta;r,1)\,dr\ \ge\ \frac1{\Lambda_0}-(1+\Lambda_1+2\Lambda_0)\,\delta .
--   $$
--
--   This is the upper-barrier counterpart of the event inclusion in the proof of Lemma 4.7. In that proof the contract $(C_0,1)$ is run until the quitting time $\tau$ or $T_\delta$. The utility $X$ is driven by a Brownian motion, so it may exceed the upper barrier $\overline L^\theta$. From a point above $\overline L^\theta$ no admissible continuation exists by (2.18), so the contract (4.13) must also be stopped when $X$ reaches $\overline L^\theta$ (and continued with $(C_0,0)$). This lemma shows that reaching $\overline L^\theta$ within time $\delta$ requires a Brownian increment of order $1/\Lambda_0$. That event has small probability, so the correction does not affect the estimate (4.14).
--
--   **Formalization Note** The statement is pathwise for a fixed $\omega$. The barrier gap $\overline L^\theta_s-\underline L^\theta_s\ge c^\theta_s\ge1/\Lambda_0$ comes from $R^\theta\le\overline L^\theta$ (Assumption 2.7) and $c^\theta\ge1/\Lambda_0$ (Assumption 3.1).
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Lemma 4.7 (4.13) p. 21 and its proof pp. 42-43 ("x − L_s ≤ δ + Λ1δ", "−∫(f(θ;r,C0) + H̃(θ;r,1))dr ≤ Cδ"); upper-barrier counterpart needed for admissibility (4.13) ∈ A^θ_{t,x} in view of (2.18).

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace DynPrincipalAgent.HJB
theorem lemma_4_7_upper_inclusion {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) (h31 : M.A31) {Ω : Type} (t : ℝ≥0) (δ x : ℝ)
    (hx : x ≤ M.Lund θ t + δ) (hδT : (t : ℝ) + δ ≤ M.T) (J : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (s : ℝ≥0) (hts : t ≤ s) (hsδ : (s : ℝ) ≤ t + δ)
    (hup : M.Lbar θ s ≤ M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => 1) J s ω) :
    1 / M.Λ₀ - (1 + M.Λ₁ + 2 * M.Λ₀) * δ ≤
      (J s ω - J t ω) - ∫ r in Icc (t : ℝ) s, M.Ih θ r 1 := by sorry
end DynPrincipalAgent.HJB
