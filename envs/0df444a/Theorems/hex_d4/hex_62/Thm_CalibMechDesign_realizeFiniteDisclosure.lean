-- Prove2me | Theorems.hex_d4.hex_62.Thm_CalibMechDesign_realizeFiniteDisclosure
-- name    : CalibMechDesign.realizeFiniteDisclosure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:26:18.46076+00:00
-- url     : https://prove2.me/theorems/d4622167-42d0-5133-99c9-06cfcf0a8f94
-- title:
--   A persistent independent device for a two-stage outcome
-- statement:
--   Under a closed feasibility condition on belief-rule pairs, a two-stage outcome admits a finite independent device with law $\eta$, state-dependent labels $\pi(\omega,e)$, posterior weights $w_j$, posterior beliefs $\mu_j$ and feasible allocation rules $r_j$. They satisfy
--   $$p(\omega)\sum_{e:\pi(\omega,e)=j}\eta(e)=w_j\mu_j(\omega),\qquad v(a,t,\omega)=p(\omega)f(t\mid\omega)\sum_e\eta(e)r_{\pi(\omega,e)}(a\mid t).$$
--
--   This is the form of a finite belief split used in constructing a repeated mechanism.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix C.1, p. 48, construction following (C.22), also Appendix C.2.2, Steps 2–3, p. 60.

import Theorems.hex_dd.hex_1d.Thm_CalibMechDesign_finiteTwoStageMoments
import Theorems.hex_2b.hex_3a.Thm_CalibMechDesign_finiteExperimentDevice
open CalibMechDesign Finset

theorem CalibMechDesign.realizeFiniteDisclosure {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A]
    (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (f : Ω → Θ → ℝ)
    (C : Belief Ω → (Θ → A → ℝ) → Prop)
    (hC : IsClosed {z : Belief Ω × (Θ → Belief A) | C z.1 (fun t => (z.2 t).val)})
    (v : A → Θ → Ω → ℝ) (hv : TwoStageImplementableWith p f C v) :
    ∃ (n l : ℕ) (η : Fin l → ℝ) (π : Ω → Fin l → Fin n) (w : Fin n → ℝ)
      (μ : Fin n → Belief Ω) (r : Fin n → Θ → Belief A),
      η ∈ stdSimplex ℝ (Fin l) ∧ w ∈ stdSimplex ℝ (Fin n) ∧
      (∀ j, C (μ j) (fun t => (r j t).val)) ∧
      (∀ ω j, p ω * (∑ e, if π ω e = j then η e else 0) = w j * (μ j).val ω) ∧
      ∀ a t ω, v a t ω = p ω * f ω t * ∑ e, η e * (r (π ω e) t).val a := by sorry
