-- Prove2me | Theorems.hex_d6.hex_ae.Thm_PriorAgnosticAgg_outcomeLoss_sub_expand
-- name    : PriorAgnosticAgg.outcomeLoss_sub_expand
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:42:40.907642+00:00
-- url     : https://prove2.me/theorems/d6ae91e0-1a9b-559d-a594-6800e65a0be7
-- title:
--   Squared-loss difference expansion (proof of Lemma 2.1)
-- statement:
--   Let $t\in[0,1]$ and let the outcome $\omega\in\{0,1\}$ be drawn from $\mathrm{Bern}(t)$. For a forecast $y$, write $\mathbb E_{\omega\sim\mathrm{Bern}(t)}[(y-\omega)^2]=t(y-1)^2+(1-t)y^2$ for its expected squared loss. Then for all real $y,b,t$,
--   $$\mathbb E\big[(y-\omega)^2\big]-\mathbb E\big[(b-\omega)^2\big]=(y-b)^2+2\,(y-b)(b-t).$$
--
--   This is the expansion step in the proof of Lemma 2.1 (Appendix A), with the outcome integrated out given the state. Taking $y=f(x(s))$, $b=f^{\mathrm{Bayes}}(x(s))$ and $t=\theta$, it splits the regret into the mean squared distance $\mathbb E[(f-f^{\mathrm{Bayes}})^2]$ plus a cross term, which vanishes because $f^{\mathrm{Bayes}}=\mathbb E[\theta\mid s]$.
--
--   **Formalization Note** The expected loss is the mission's `outcomeLoss y t`.
-- source:
--   arXiv:2604.24517v2, Appendix A, proof of Lemma 2.1, second display, p. 27

import Mathlib
import Definitions.hex_cd.hex_d0.Def_PriorAgnosticAgg_Instance

namespace PriorAgnosticAgg
theorem outcomeLoss_sub_expand (y b t : ℝ) :
    outcomeLoss y t - outcomeLoss b t = (y - b) ^ 2 + 2 * (y - b) * (b - t) := by sorry
end PriorAgnosticAgg
