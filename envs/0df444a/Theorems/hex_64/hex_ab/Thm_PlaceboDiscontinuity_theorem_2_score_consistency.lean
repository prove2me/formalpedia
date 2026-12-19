-- Prove2me | Theorems.hex_64.hex_ab.Thm_PlaceboDiscontinuity_theorem_2_score_consistency
-- name    : PlaceboDiscontinuity.theorem_2_score_consistency
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:41:30.152984+00:00
-- url     : https://prove2.me/theorems/64ab951a-b9e7-5650-beef-808204a985c7
-- title:
--   Consistency of the estimated scores: $\hat s_\pm\to_p s_\pm$
-- statement:
--   Work under the conditions of Theorem 2 in the sharp design, with $h_n=c_hn^{-1/5}$, $b_n=c_bn^{-1/5}$, $\xi=c_h/c_b$, uniformly integrable conditional laws of $Y$, $W_j$, $Z_j$, $Z_jW_k$, $Z_jY$ given $D=d$ on $D(\varepsilon)$, and invertible limit matrices $\Gamma_{\pm,1}$, $\Psi_{\pm,1}$, $\Psi_{\pm,2}$, $\Gamma_{+,2}$. Then the estimated score vectors of p. 65 converge in probability, coordinate by coordinate, to their population counterparts:
--
--   $$
--   \hat s_+\xrightarrow{p}s_+=\Bigl(e_{+,w}^\top\Psi_{+,1}^{-1},\ -\xi^3e_{+,w}^\top\Psi_{+,1}^{-1}\Omega_+\,e_2^\top\Psi_{+,2}^{-1},\ (\gamma_{+,j}-\gamma_{-,j})e_0^\top\Gamma_{+,1}^{-1},\ -\xi^3(\gamma_{+,j}-\gamma_{-,j})e_0^\top\Gamma_{+,1}^{-1}\Lambda_+\,e_2^\top\Gamma_{+,2}^{-1}\Bigr)_{j\le q},
--   $$
--
--   $$
--   \hat s_-\xrightarrow{p}s_-=\Bigl(-e_{+,w}^\top\Psi_{-,1}^{-1},\ \xi^3e_{+,w}^\top\Psi_{-,1}^{-1}\Omega_-\,e_2^\top\Psi_{-,2}^{-1}\Bigr).
--   $$
--
--   Here $e_{+,w}=(1,0,\beta^{w\top}_{+,0})^\top$, and $\Psi_{\pm,k}$, $\Gamma_{+,k}$, $\Omega_\pm$, $\Lambda_+$ are the kernel-moment limits of Lemmas F.1-F.8.
--
--   These limits feed Slutsky's lemma in the proof of Theorem 2: they turn the estimated linear score $\hat s^\top\mathbf X_n$ into the fixed linear combination $s^\top\mathbf X_n$.
--
--   **Formalization Note.** Convergence is `ConvInProbVec` (outer probabilities). $s_\pm$ are `Design.sP` and `Design.sM` with $\xi=c_h/c_b$; the first block of $s_-$ carries the sign of $\hat s_-$.
-- source:
--   Rahul Singh and Moses Stewart, Placebo Discontinuity Design, arXiv:2507.12693v2, https://arxiv.org/abs/2507.12693, Appendix F, proof of Theorem 2, step ii (p. 68-69) and step iii (p. 69).

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model
import Definitions.hex_34.hex_ce.Def_PlaceboDiscontinuity_Estimators
import Definitions.hex_8a.hex_08.Def_PlaceboDiscontinuity_Asymptotics
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix

namespace PlaceboDiscontinuity

theorem theorem_2_score_consistency {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} {𝒰 Hy Hw Ha : Type*}
    [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (O : Design q) (P : Measure Ω) (X : ℕ → Ω → Obs q)
    (ε : ℝ) (Zε : Set (Vec q)) (K : ℝ → ℝ) (ch cb : ℝ) (g : Side → ℝ → ℝ) (γ : Side → Vec q)
    (hc : Thm2Conditions M O P X ε Zε K ch cb g γ)
    (hui : O.DesignUI ε) (hsharp : M.IsSharp ε)
    (hinv : (∀ s : Side, IsUnit (O.Gamma1 K s).det ∧ IsUnit (O.Psi1 K s).det ∧
      IsUnit (O.Psi2 K s).det) ∧ IsUnit (O.Gamma2 K Side.plus).det) :
    ConvInProbVec P (fun n ω => (tuningAt K O.dstar ch cb n).sHatP γ (path X ω) n)
        (O.sP K (ch / cb) γ) ∧
      ConvInProbVec P (fun n ω => (tuningAt K O.dstar ch cb n).sHatM (path X ω) n)
        (O.sM K (ch / cb)) := by sorry

end PlaceboDiscontinuity
