-- Prove2me | Theorems.hex_55.hex_6b.Thm_DynPrincipalAgent_HJB_quit_drop_path
-- name    : DynPrincipalAgent.HJB.quit_drop_path
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:35:14.277339+00:00
-- url     : https://prove2.me/theorems/556becbe-8029-5e70-a068-48f91873a6aa
-- title:
--   Drop of the forward utility at a quitting time
-- statement:
--   Let Assumptions 2.2 and 3.1 hold. Fix a path $\omega$, a type $\theta$, a hiring time $\sigma\in[0,T]$ and sensitivity and payment paths $Z,\eta$. Let $J$ be a path of $\int Z\,dB$ that is continuous on $[\sigma,T]$, and assume the drift $r\mapsto f(\theta;r,\eta_r)+H(\theta;r,Z_r)$ is integrable on $[\sigma,T]$. Consider the forward utility (2.14) of an agent of type $\theta$ hired at $\sigma$ at his market value,
--   $$\mathcal X_s=R^\theta_\sigma-\int_\sigma^s\big[f(\theta;r,\eta_r)+H(\theta;r,Z_r)\big]dr+(J_s-J_\sigma),\qquad s\in[\sigma,T],$$
--   and his quitting time $\rho=\inf\{s\in[\sigma,T]:\mathcal X_s\le\underline L^\theta_s\}\wedge T$. If $\rho<T$, then
--   $$J_\rho-J_\sigma-\int_\sigma^\rho\big[f(\theta;r,\eta_r)+H(\theta;r,Z_r)\big]dr\le-\frac1{\Lambda_0}+\Lambda_1(\rho-\sigma).$$
--
--   This is the pathwise identity at the start of the proof of Proposition 6.1 (i): an agent who quits before $T$ has seen his forward utility fall from $R^\theta_\sigma=\underline L^\theta_\sigma+c^\theta_\sigma\ge\underline L^\theta_\sigma+1/\Lambda_0$ to the barrier $\underline L^\theta_\rho$, and the barrier moves at most at rate $\Lambda_1$. In particular the hitting time is attained, $\mathcal X_\rho\le\underline L^\theta_\rho$, by continuity of the path.
--
--   **Formalization Note** The quitting time is Mathlib's `hittingBtwn` of $(-\infty,0]$ by $\mathcal X-\underline L^\theta$ on $[\sigma,T]$, exactly as in `Model.IsAssoc`, with start value $x=R^\theta_\sigma$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, proof of Proposition 6.1 (i), Appendix p. 45 (first display), with (2.14), (3.1), (3.9) and Assumption 3.1 (i), (iii).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
theorem quit_drop_path {Ω : Type} [MeasurableSpace Ω] {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (hM : M.Standing) (θ : Θ) (σ : ℝ≥0) (x : ℝ)
    (hx : x = M.R θ σ) (η Z J : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hlt : hittingBtwn (fun (s : ℝ≥0) ω' => M.fwd θ σ x η Z J s ω' - M.Lund θ s) (Iic 0) σ M.T ω < M.T)
    (hJc : ContinuousOn (fun s => J s ω) (Icc σ M.T))
    (hd : IntegrableOn (M.drift θ η Z ω) (Icc (σ : ℝ) M.T)) :
    J (hittingBtwn (fun (s : ℝ≥0) ω' => M.fwd θ σ x η Z J s ω' - M.Lund θ s) (Iic 0) σ M.T ω) ω -
        J σ ω - ∫ r in Icc (σ : ℝ)
          ((hittingBtwn (fun (s : ℝ≥0) ω' => M.fwd θ σ x η Z J s ω' - M.Lund θ s) (Iic 0) σ M.T ω
            : ℝ≥0) : ℝ),
          M.drift θ η Z ω r ≤
      -(1 / M.Λ₀) + M.Λ₁ * (((hittingBtwn (fun (s : ℝ≥0) ω' => M.fwd θ σ x η Z J s ω' -
        M.Lund θ s) (Iic 0) σ M.T ω : ℝ≥0) : ℝ) - σ) := by sorry
end DynPrincipalAgent.HJB
