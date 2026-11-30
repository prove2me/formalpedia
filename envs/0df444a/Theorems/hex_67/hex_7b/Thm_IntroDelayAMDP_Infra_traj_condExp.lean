-- Prove2me | Theorems.hex_67.hex_7b.Thm_IntroDelayAMDP_Infra_traj_condExp
-- name    : IntroDelayAMDP.Infra.traj_condExp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:18:24.10938+00:00
-- url     : https://prove2.me/theorems/677ba304-1c7e-5fb4-a860-71482efc6878
-- title:
--   Conditional law of an episode's trajectory given the past
-- statement:
--   Let Algorithm 1 run on the random tape, let $\kappa<K$ and $h<H$, and write $\tau^h_\kappa=(s_{\kappa,0},a_{\kappa,0},\dots,s_{\kappa,h},a_{\kappa,h})$ for the first $h+1$ steps of episode $\kappa$. For every bounded function $f(\omega,t)$ of the tape and of a partial trajectory $t$ such that $f(\cdot,t)$ is $\mathcal F_\kappa$-measurable for every $t$,
--
--   $$
--   \mathbb E\bigl[f(\omega,\tau^h_\kappa)\,\big|\,\mathcal F_\kappa\bigr]=\sum_{t}\Pr\nolimits_{\pi_\kappa}(\tau^h=t)\,f(\omega,t)\qquad\text{almost surely,}
--   $$
--
--   where $\Pr_{\pi_\kappa}(\tau^h=t)=\mathbb 1[s_0=s_0]\prod_{h'<h}P(s_{h'+1}\mid s_{h'},a_{h'})\prod_{h'\le h}\pi_\kappa(a_{h'}\mid s_{h'})$ (`trajProb`) is the probability of $t$ under the policy $\pi_\kappa$ of episode $\kappa$ and the true transition $P$.
--
--   This is the statement "given $\mathcal F_{\kappa-1}$, episode $\kappa$ follows $\pi_\kappa$" used throughout Appendix A (Lemmas A.4, A.6, A.9–A.11, A.14).
--
--   **Formalization Note** The paper's $\mathcal F_{\kappa-1}$ (1-based) is `tapeFilt κ` with 0-based episodes.
-- source:
--   Kulkarni–Nguyen–Chang–Dai, Introducing Feedback Delays to Non-Delayed Adversarial MDPs, STOC 2027 submission #84 (manuscript sha256 a639c54c…5e3530), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/84.pdf, Section 2.1 p.12 and proof of Lemma A.4, p.32 ("Given $\mathcal G$, episode $\kappa$ follows $\pi_\kappa$").

import Mathlib
import Definitions.hex_87.hex_17.Def_IntroDelayAMDP_LayeredSpace
import Definitions.hex_09.hex_c0.Def_IntroDelayAMDP_IsTransition
import Definitions.hex_ca.hex_a0.Def_IntroDelayAMDP_tapeMeasure
import Definitions.hex_c3.hex_c8.Def_IntroDelayAMDP_tapeFilt
import Definitions.hex_a7.hex_7f.Def_IntroDelayAMDP_alg1Policy
import Definitions.hex_ae.hex_8f.Def_IntroDelayAMDP_alg1Traj
import Definitions.hex_d0.hex_43.Def_IntroDelayAMDP_trajProb

namespace IntroDelayAMDP.Infra

open MeasureTheory

/-- Conditional law of the trajectory prefix of episode `κ` given the past episodes. -/
theorem traj_condExp {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A]
    {H K : ℕ} (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (p : AlgParams) (κ : ℕ) (hκ : κ < K) (h : ℕ) (hh : h < H)
    (f : Tape St A K H → (Fin (h + 1) → St × A) → ℝ)
    (hf : ∀ t, Measurable[tapeFilt St A K H κ] (fun ω => f ω t))
    (hfb : ∃ B : ℝ, ∀ ω t, |f ω t| ≤ B) :
    (tapeMeasure St A K H)[fun ω => f ω (fun i => alg1Traj L P ℓ p ω κ i) | tapeFilt St A K H κ]
      =ᵐ[tapeMeasure St A K H]
        fun ω => ∑ t, trajProb L P (alg1Policy L P ℓ p ω κ) t * f ω t := by sorry

end IntroDelayAMDP.Infra
