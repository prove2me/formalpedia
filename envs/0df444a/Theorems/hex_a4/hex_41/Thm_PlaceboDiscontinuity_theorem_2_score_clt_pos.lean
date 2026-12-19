-- Prove2me | Theorems.hex_a4.hex_41.Thm_PlaceboDiscontinuity_theorem_2_score_clt_pos
-- name    : PlaceboDiscontinuity.theorem_2_score_clt_pos
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:29:03.207216+00:00
-- url     : https://prove2.me/theorems/a4415afa-f8ff-5090-818f-209a9cab2c99
-- title:
--   Asymptotic normality of the estimated score $\hat s^\top\mathbf X_n$ ($q\ge1$)
-- statement:
--   Work under the conditions of Theorem 2 in the sharp design, with at least one placebo coordinate ($q=\dim(w)\ge1$), $h_n=c_hn^{-1/5}$, $b_n=c_bn^{-1/5}$ and $\xi=c_h/c_b$. Assume uniformly integrable conditional laws of $Y$, $W_j$, $Z_j$, $Z_jW_k$, $Z_jY$ given $D=d$ on $D(\varepsilon)$, and invertible limit matrices $\Gamma_{\pm,1}$, $\Psi_{\pm,1}$, $\Psi_{\pm,2}$, $\Gamma_{+,2}$.
--
--   Let $X_{i,+}$ and $X_{i,-}$ be the score vectors of p. 65: kernel-weighted products of $R_{i,1}$, $R_{i,2}$, $Z_i$ with the true residuals $\varepsilon_{i,y}=Y_i-g_\pm(D_i-d^*)-W_i^\top\gamma_\pm$ and $\varepsilon_{i,w_j}=W_{i,j}-\mu_{w_j}(D_i-d^*)$. Let
--
--   $$
--   \mathbf X_{n,\pm}=\frac{1}{\sqrt{nh_n}}\sum_{i=1}^n X_{i,\pm},
--   $$
--
--   and let $\hat s_\pm$ be the estimated score coefficients of p. 65. Then
--
--   $$
--   \hat s_+^\top\mathbf X_{n,+}+\hat s_-^\top\mathbf X_{n,-}\ \xrightarrow{d}\ N(0,V),\qquad V=s_+^\top\Sigma_{x,+}s_++s_-^\top\Sigma_{x,-}s_-,
--   $$
--
--   where $s_\pm$ are the population scores of p. 69 and $\Sigma_{x,\pm}$ the matrices of Lemma F.11.
--
--   This collects steps i-iii of the proof of Theorem 2: the Lyapunov central limit theorem for the score array (Cramér–Wold), the consistency $\hat s_\pm\to_p s_\pm$, and Slutsky's lemma. Combined with Corollary 2 it gives the limit distribution of Theorem 2.
--
--   **Formalization Note.** Convergence in distribution is `ConvInDistNormal`: distribution functions converge at continuity points of $N(0,V)$. The minus-side score $s_-$ carries the sign of $\hat s_-$, as in `Design.sM`. The hypothesis $q\ge1$ matches the paper, which always has a placebo outcome. Assumption 7d bounds the $(2+\zeta)$-moment of $\varepsilon_y$ only inside its quantifier over $j$, so the Lyapunov step needs $q\ge1$.
-- source:
--   Rahul Singh and Moses Stewart, Placebo Discontinuity Design, arXiv:2507.12693v2, https://arxiv.org/abs/2507.12693, Appendix F, proof of Theorem 2, steps i-iii, pp. 66-69; Assumption 7d (p. 26).

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model
import Definitions.hex_34.hex_ce.Def_PlaceboDiscontinuity_Estimators
import Definitions.hex_8a.hex_08.Def_PlaceboDiscontinuity_Asymptotics
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix

namespace PlaceboDiscontinuity
theorem theorem_2_score_clt_pos {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} {𝒰 Hy Hw Ha : Type*}
    [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (O : Design q) (P : Measure Ω) (X : ℕ → Ω → Obs q)
    (ε : ℝ) (Zε : Set (Vec q)) (K : ℝ → ℝ) (ch cb : ℝ) (g : Side → ℝ → ℝ) (γ : Side → Vec q)
    (hc : Thm2Conditions M O P X ε Zε K ch cb g γ)
    (hui : O.DesignUI ε) (hsharp : M.IsSharp ε) (hq : 0 < q)
    (hinv : (∀ s : Side, IsUnit (O.Gamma1 K s).det ∧ IsUnit (O.Psi1 K s).det ∧
      IsUnit (O.Psi2 K s).det) ∧ IsUnit (O.Gamma2 K Side.plus).det) :
    ConvInDistNormal P (fun n ω =>
        (tuningAt K O.dstar ch cb n).sHatP γ (path X ω) n ⬝ᵥ
            ((Real.sqrt (n * (bwSeq ch n)))⁻¹ • ∑ i ∈ Finset.range n, O.XP (tuningAt K O.dstar ch cb n) g γ (X i ω)) +
          (tuningAt K O.dstar ch cb n).sHatM (path X ω) n ⬝ᵥ
            ((Real.sqrt (n * (bwSeq ch n)))⁻¹ • ∑ i ∈ Finset.range n, O.XM (tuningAt K O.dstar ch cb n) g γ (X i ω)))
      (O.Vvar K ch cb g γ) := by sorry
end PlaceboDiscontinuity
