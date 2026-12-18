-- Prove2me | Theorems.hex_4c.hex_79.Thm_SFTvsICL_proposition_g_3
-- name    : SFTvsICL.proposition_g_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:01.399499+00:00
-- url     : https://prove2.me/theorems/4c797832-39fb-5541-b45b-9255cf5f849a
-- title:
--   Proposition G.3 — (√(A + x) − √A)/x is strictly decreasing with range (0, 1/(2√A))
-- statement:
--   For $A>0$, the function $f(x)=(\sqrt{A+x}-\sqrt A)/x$ is strictly decreasing on $(0,\infty)$, with $\lim_{x\downarrow0}f(x)=1/(2\sqrt A)$ and $\lim_{x\to\infty}f(x)=0$. It maps $(0,\infty)$ onto $(0,1/(2\sqrt A))$.
--
--   Differences from the source:
--   none.
-- source:
--   Fengzhuo Zhang, Zhuoran Yang and Dirk Bergemann, Supervised Fine-Tuning vs. In-Context Learning: An Equilibrium Analysis of LLM Personalization under Congestion, arXiv:2607.14371v1, Proposition G.3, p. 77

import Mathlib

namespace SFTvsICL

open Set Filter Topology

/-- **Proposition G.3** (arXiv:2607.14371v1, p. 77). For `A > 0`, `f(x) = (√(A + x) − √A)/x` is
strictly decreasing on `(0, ∞)`, `lim_{x↓0} f(x) = 1/(2√A)`, `lim_{x→∞} f(x) = 0`, and `f` maps
`(0, ∞)` onto `(0, 1/(2√A))`. -/
theorem proposition_g_3 (A : ℝ) (hA : 0 < A) :
    let f : ℝ → ℝ := fun x => (Real.sqrt (A + x) - Real.sqrt A) / x
    StrictAntiOn f (Ioi 0) ∧ Tendsto f (𝓝[>] 0) (𝓝 (1 / (2 * Real.sqrt A))) ∧
      Tendsto f atTop (𝓝 0) ∧ f '' Ioi 0 = Ioo 0 (1 / (2 * Real.sqrt A)) := by sorry

end SFTvsICL
