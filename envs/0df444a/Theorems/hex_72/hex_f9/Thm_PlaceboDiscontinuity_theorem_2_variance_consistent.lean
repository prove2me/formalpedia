-- Prove2me | Theorems.hex_72.hex_f9.Thm_PlaceboDiscontinuity_theorem_2_variance_consistent
-- name    : PlaceboDiscontinuity.theorem_2_variance_consistent
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:25:53.611798+00:00
-- url     : https://prove2.me/theorems/72f94cde-3e26-5f8d-828c-f0edc12def87
-- title:
--   Consistency of the variance estimator: $\hat V\to_p V$
-- statement:
--   Work under the conditions of Theorem 2 in the sharp design, with $h_n=c_hn^{-1/5}$, $b_n=c_bn^{-1/5}$, uniformly integrable conditional laws of $Y$, $W_j$, $Z_j$, $Z_jW_k$, $Z_jY$ given $D=d$ on $D(\varepsilon)$, and invertible limit matrices $\Gamma_{\pm,1}$, $\Psi_{\pm,1}$, $\Psi_{\pm,2}$, $\Gamma_{+,2}$. Let
--
--   $$
--   \hat V=\hat s_+^\top\Bigl(\frac{1}{nh_n}\sum_{i=1}^n\tilde X_{i,+}\tilde X_{i,+}^\top\Bigr)\hat s_++\hat s_-^\top\Bigl(\frac{1}{nh_n}\sum_{i=1}^n\tilde X_{i,-}\tilde X_{i,-}^\top\Bigr)\hat s_-,
--   $$
--
--   where $\tilde X_{i,\pm}$ replaces the residual $\varepsilon_{i,y}$ in $X_{i,\pm}$ by $\hat\varepsilon_{i,y}=Y_i-R_{i,2}^\top\hat\pi_\pm-W_i^\top\hat\gamma_\pm$ and $\varepsilon_{i,w_j}$ by $\hat\varepsilon_{i,w_j}=W_{i,j}-R_{i,2}^\top\hat\kappa^{w_j}_+$ (p. 69). Then
--
--   $$
--   \hat V\ \xrightarrow{p}\ V=s_+^\top\Sigma_{x,+}s_++s_-^\top\Sigma_{x,-}s_-.
--   $$
--
--   This is the second claim of Theorem 2; it makes the Wald-type confidence intervals for $\tau_0$ feasible.
--
--   **Formalization Note.** Convergence in probability is `ConvInProb` (outer probabilities); $\hat V$ is `Tuning.VHat`, whose third block of $\hat s_+$ carries the true $\gamma_{+,j}-\gamma_{-,j}$, as printed on p. 65.
-- source:
--   Rahul Singh and Moses Stewart, Placebo Discontinuity Design, arXiv:2507.12693v2, https://arxiv.org/abs/2507.12693, Theorem 2, p. 29 (second claim), and the definition of $\hat V$ at the end of the proof of Theorem 2, p. 69.

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model
import Definitions.hex_34.hex_ce.Def_PlaceboDiscontinuity_Estimators
import Definitions.hex_8a.hex_08.Def_PlaceboDiscontinuity_Asymptotics
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix

namespace PlaceboDiscontinuity

theorem theorem_2_variance_consistent {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} {𝒰 Hy Hw Ha : Type*}
    [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (O : Design q) (P : Measure Ω) (X : ℕ → Ω → Obs q)
    (ε : ℝ) (Zε : Set (Vec q)) (K : ℝ → ℝ) (ch cb : ℝ) (g : Side → ℝ → ℝ) (γ : Side → Vec q)
    (hc : Thm2Conditions M O P X ε Zε K ch cb g γ)
    (hui : O.DesignUI ε) (hsharp : M.IsSharp ε)
    (hinv : (∀ s : Side, IsUnit (O.Gamma1 K s).det ∧ IsUnit (O.Psi1 K s).det ∧
      IsUnit (O.Psi2 K s).det) ∧ IsUnit (O.Gamma2 K Side.plus).det) :
    ConvInProb P (fun n ω => (tuningAt K O.dstar ch cb n).VHat γ (path X ω) n) (O.Vvar K ch cb g γ) := by sorry

end PlaceboDiscontinuity
