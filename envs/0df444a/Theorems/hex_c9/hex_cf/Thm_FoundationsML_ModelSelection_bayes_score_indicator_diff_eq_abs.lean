-- Prove2me | Theorems.hex_c9.hex_cf.Thm_FoundationsML_ModelSelection_bayes_score_indicator_diff_eq_abs
-- name    : FoundationsML.ModelSelection.bayes_score_indicator_diff_eq_abs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:16:49.781045+00:00
-- url     : https://prove2.me/theorems/c9cf4ea3-b950-46c4-ab8d-0672b7384dac
-- title:
--   $b(1_{u<0}-1_{b<0})=|b|\,1_{\mathrm{sign\ disagreement}}$ (proof of Lemma 4.5)
-- statement:
--   The sign step in the proof of Lemma 4.5.
--
--   For real numbers $u$ and $b$ (in the application, $u=h(x)$ is a score and $b=h^*(x)$ the Bayes score),
--   $$b\,\big(1_{u<0}-1_{b<0}\big)=|b|\;1_{(u<0\,\wedge\,b\ge0)\,\vee\,(u\ge0\,\wedge\,b<0)}.$$
--
--   The event on the right is exactly the event that the sign classifiers $f_h(x)$ and $f_{h^*}(x)$ (with the convention $f(x)=+1$ iff the score is $\ge0$) disagree. Integrating this identity against $2D_X$ turns the second step of the proof of Lemma 4.5, $R(h)-R(h^*)=\mathbb E[2h^*(x)(1_{h(x)<0}-1_{h^*(x)<0})]$, into the exact excess-error identity
--   $$R(h)-R^*=2\,\mathbb E_{x\sim D_X}\big[|h^*(x)|\,1_{f_h(x)\ne f_{h^*}(x)}\big].$$
--   The book's version $1_{h(x)h^*(x)\le0}$ of this disagreement event also counts points where $h(x)=0<h^*(x)$, which is why Lemma 4.5 holds as stated only as an inequality.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, proof of Lemma 4.5, p. 75, second line of the display (2[h*(x)] sgn(h*(x)) 1_{...})

import Mathlib

namespace FoundationsML.ModelSelection

/-- The pointwise sign step in the proof of Lemma 4.5 (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, Section 4.7, p. 75): with `u = h(x)` and
`b = h*(x)`, `b (1_{u<0} − 1_{b<0}) = |b| · 1_{(u<0 ∧ b≥0) ∨ (u≥0 ∧ b<0)}`, i.e. the indicator
difference is nonzero exactly where the sign classifiers of `h` and `h*` disagree. -/
theorem bayes_score_indicator_diff_eq_abs (u b : ℝ) :
    b * ((if u < 0 then (1 : ℝ) else 0) - (if b < 0 then (1 : ℝ) else 0)) =
      |b| * (if (u < 0 ∧ 0 ≤ b) ∨ (0 ≤ u ∧ b < 0) then (1 : ℝ) else 0) := by sorry

end FoundationsML.ModelSelection
