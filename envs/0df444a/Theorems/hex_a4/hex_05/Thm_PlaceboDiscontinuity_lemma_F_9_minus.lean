-- Prove2me | Theorems.hex_a4.hex_05.Thm_PlaceboDiscontinuity_lemma_F_9_minus
-- name    : PlaceboDiscontinuity.lemma_F_9_minus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:26:01.152945+00:00
-- url     : https://prove2.me/theorems/a4058a09-06db-59f0-8c07-e9d5f0083d3f
-- title:
--   Lemma F.9 (left side): decomposition of $\hat\Psi_{-,1}^{-1}\sqrt{nh_n}\,\hat\eta_{-,IV}$
-- statement:
--   This is the left-side counterpart of Lemma F.9 (p. 64); the proof of Corollary 2 (p. 81) states that "the − IV terms are handled identically".
--
--   Work under the conditions of Theorem 2 with $h_n=c_hn^{-1/5}$, $b_n=c_bn^{-1/5}$, uniformly integrable conditional laws of $Y$, $W_j$, $Z_j$, $Z_jW_k$, $Z_jY$ given $D=d$ on $\mathcal D(\epsilon)$, and $\Psi_{-,1}$, $\Psi_{-,2}$ invertible. Let $C=c_h^{5/2}$, $\varepsilon^-_{i,y}=Y_i-g_-(D_i-d^*)-W_i^\top\gamma_-$, and let $\delta_{i,-}=b_n^{-1}\mathbf 1\{D_i<d^*\}K(|D_i-d^*|/b_n)$ be the left-side local quadratic weights. The estimated bias term $\hat\eta_{-,IV}=\tfrac{h_n^2}{2}\hat g^{(2)}_-(0)\hat\Omega_-$ satisfies
--
--   $$
--   \hat\Psi_{-,1}^{-1}\sqrt{nh_n}\,\hat\eta_{-,IV}
--   =\sqrt{nh_n}\,h_n^2\,\Big[e_2^\top\hat\Psi_{-,2}^{-1}\frac{1}{nb_n^2}\sum_{i=1}^n\delta_{i,-}\begin{pmatrix}R_{i,2}\\ Z_i\end{pmatrix}\varepsilon^-_{i,y}\Big]\hat\Psi_{-,1}^{-1}\hat\Omega_-
--   +\Psi_{-,1}^{-1}\eta_{-,IV}+o_p(1),
--   $$
--
--   with $\eta_{-,IV}=\tfrac C2 g_-^{(2)}(0)\Omega_-$.
--
--   Together with Lemma F.9 it shows that the bias correction removes the leading bias $\Psi_{\pm,1}^{-1}\eta_{\pm,IV}$ on both sides of the cutoff, at the price of the score terms collected in Corollary 2.
--
--   **Formalization Note.** Convergence in probability is coordinatewise, with outer probabilities; $e_2^\top$ selects the coordinate of the quadratic term of $R_{i,2}$.
-- source:
--   Rahul Singh and Moses Stewart, Placebo Discontinuity Design, arXiv:2507.12693v2, https://arxiv.org/abs/2507.12693, Lemma F.9 (p. 64), left side as used in the proof of Corollary 2 (pp. 80-81: 'The − IV terms are handled identically').

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model
import Definitions.hex_34.hex_ce.Def_PlaceboDiscontinuity_Estimators
import Definitions.hex_8a.hex_08.Def_PlaceboDiscontinuity_Asymptotics

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix

namespace PlaceboDiscontinuity

/-- Lemma F.9, left side (p. 64; "the − terms are handled identically", p. 81). Under the conditions
of Theorem 2 (and `Ψ_{−,1}`, `Ψ_{−,2}` invertible), with `C = c_h^{5/2}`,
`Ψ̂_{−,1}⁻¹√(nh_n) η̂_{−,IV} = √(nh_n) h_n² e₂ᵀΨ̂_{−,2}⁻¹((n b_n²)⁻¹ Σ δ_{i,−}(R_{i,2}; Z_i)ε_{i,y}^−) Ψ̂_{−,1}⁻¹Ω̂_−
  + Ψ_{−,1}⁻¹η_{−,IV} + o_p(1)`, where `ε_{i,y}^− = Y_i − g_−(D_i − d*) − W_iᵀγ_−`. -/
theorem lemma_F_9_minus {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} {𝒰 Hy Hw Ha : Type*}
    [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (O : Design q) (P : Measure Ω) (X : ℕ → Ω → Obs q)
    (ε : ℝ) (Zε : Set (Vec q)) (K : ℝ → ℝ) (ch cb : ℝ) (g : Side → ℝ → ℝ) (γ : Side → Vec q)
    (hc : Thm2Conditions M O P X ε Zε K ch cb g γ)
    (hui : O.DesignUI ε)
    (hinv : IsUnit (O.Psi1 K Side.minus).det ∧ IsUnit (O.Psi2 K Side.minus).det) :
    ConvInProbVec P (fun n ω =>
        ((tuningAt K O.dstar ch cb n).PsiHat1 Side.minus (path X ω) n)⁻¹ *ᵥ
            (Real.sqrt (n * (bwSeq ch n)) • (tuningAt K O.dstar ch cb n).etaHatIV Side.minus (path X ω) n) -
          (Real.sqrt (n * (bwSeq ch n)) * (bwSeq ch n) ^ 2 *
              (((tuningAt K O.dstar ch cb n).PsiHat2 Side.minus (path X ω) n)⁻¹ *ᵥ
                (((n : ℝ) * (bwSeq cb n) ^ 2)⁻¹ • ∑ i ∈ Finset.range n,
                  ((tuningAt K O.dstar ch cb n).wt Side.minus (bwSeq cb n) (X i ω) *
                      O.residY (g Side.minus) (γ Side.minus) (X i ω)) •
                    Sum.elim ((tuningAt K O.dstar ch cb n).R2 (X i ω)) (X i ω).Z)) (Sum.inl 2)) •
            (((tuningAt K O.dstar ch cb n).PsiHat1 Side.minus (path X ω) n)⁻¹ *ᵥ
              (tuningAt K O.dstar ch cb n).OmegaHat Side.minus (path X ω) n) -
          (O.Psi1 K Side.minus)⁻¹ *ᵥ O.etaIV K ch Side.minus (g Side.minus))
      (fun _ => 0) := by sorry

end PlaceboDiscontinuity
