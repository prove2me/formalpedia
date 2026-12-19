-- Prove2me | Theorems.hex_9c.hex_49.Thm_PlaceboDiscontinuity_theorem_2_tau_identified
-- name    : PlaceboDiscontinuity.theorem_2_tau_identified
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:25:53.326063+00:00
-- url     : https://prove2.me/theorems/9c492359-447b-5b4a-8c94-d55d983846ff
-- title:
--   PDD estimand equals $\tau_0$: $\tau_{pdd}=\tau_0$ in the sharp design
-- statement:
--   Consider the placebo discontinuity model in the sharp design, under the conditions of Theorem 2 (Assumptions 1-5 with bridges $h_\pm$ that are partially linear almost surely, $h_\pm(d-d^*,w)=g_\pm(d-d^*)+w^\top\gamma_\pm$ for $d\in D_\pm(\varepsilon)$, Assumptions 7-8, and the existence of the one-sided limits used in Section 5). Assume moreover that the law of the placebo outcome $W$ given $U$ at the cutoff equals its law given $U$ on $D(\varepsilon)$, and that each $W_j$ is integrable given $D=d^*$ with
--
--   $$
--   \mathbb E[W_j\mid D=d^*]=\lim_{t\downarrow 0}\mathbb E[W_j\mid D=d^*+t].
--   $$
--
--   Then the PDD estimand of equation (3) equals the target:
--
--   $$
--   \tau_{pdd}:=g_+(0^+)+\beta^{w\top}_{+,0}\gamma_+-\bigl(g_-(0^-)+\beta^{w\top}_{+,0}\gamma_-\bigr)=\tau_0=\mathbb E\bigl[Y(1,D,U,\eta_y)-Y(0,D,U,\eta_y)\mid D=d^*\bigr],
--   $$
--
--   where $g_\pm(0^\pm)$ are the one-sided limits of $g_\pm$ at $0$ and $\beta^w_{+,0}=\lim_{t\downarrow0}\mathbb E[W\mid D=d^*+t]$.
--
--   This is the identification step that lets the asymptotic theory of Section 5, which is centred at $\tau_{pdd}$ (Corollary 2), be read as inference on $\tau_0$ (Theorem 2).
--
--   **Formalization Note.** $\tau_{pdd}$ is `Design.tauPdd g γ`, whose intercepts are `gDer s (g s) 0`, the one-sided limits of $g_\pm$; the hypotheses are those of `PlaceboDiscontinuity.theorem_2_v2` that concern the model.
-- source:
--   Rahul Singh and Moses Stewart, Placebo Discontinuity Design, arXiv:2507.12693v2, https://arxiv.org/abs/2507.12693, eq. (3) p. 22 and Section 4.1 (sharp-design identification, Theorem 1 pp. 18-19); used in the proof of Theorem 2, p. 66 (with $\tau=\tau_0$) and in step 1 of the proof of Corollary 1, p. 52.

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model
import Definitions.hex_34.hex_ce.Def_PlaceboDiscontinuity_Estimators
import Definitions.hex_8a.hex_08.Def_PlaceboDiscontinuity_Asymptotics
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix

namespace PlaceboDiscontinuity

theorem theorem_2_tau_identified {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} {𝒰 Hy Hw Ha : Type*}
    [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (O : Design q) (P : Measure Ω) (X : ℕ → Ω → Obs q)
    (ε : ℝ) (Zε : Set (Vec q)) (K : ℝ → ℝ) (ch cb : ℝ) (g : Side → ℝ → ℝ) (γ : Side → Vec q)
    (hc : Thm2Conditions M O P X ε Zε K ch cb g γ)
    (hcut : ∀ j : Fin q, Integrable (fun y : ℝ × Vec q × Vec q × ℝ => y.2.1 j) (O.obs O.dstar) ∧
      Tendsto (O.muW j) (𝓝[>] 0) (𝓝 (O.muW j 0)))
    (hsharp : M.IsSharp ε) (hW : M.PlaceboOutcomeAtCutoff ε) :
    O.tauPdd g γ = M.tau0 := by sorry

end PlaceboDiscontinuity
