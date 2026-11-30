-- Prove2me | Theorems.hex_91.hex_05.Thm_HADA_answer_ratio
-- name    : HADA.answer_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:53:27.081148+00:00
-- url     : https://prove2.me/theorems/9105d641-9003-523f-9d30-2254d561ed95
-- title:
--   Privacy of a noisy answer (discrete noise)
-- statement:
--   Let $\sigma\ge1$, $i<M$, $a,a',v\in\mathbb Z$ and $D\in\mathbb N$ with $|a-a'|\le D$. Then
--   $$\nu\{\eta:a+\eta_i=v\}\le e^{D/\sigma}\,\nu\{\eta:a'+\eta_i=v\}.$$
-- source:
--   Gribelyuk–Lin–Lyu–Majid–Woodruff–Yu–Zhou, Adaptive Data Analysis and Adversarial Robustness on Insertion-Deletion Streams, STOC 2027 submission #1116, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1116.pdf, Lemma 2.4 (Laplace mechanism), p.12

import Mathlib
import Definitions.hex_bd.hex_8a.Def_HADA_Defs

set_option autoImplicit false

open MeasureTheory IsRandomnessNecessaryADA.Plain

namespace HADA

/-- **Laplace answer privacy.** -/
theorem answer_ratio (M : ℕ) (σ : ℝ) (hσ : 1 ≤ σ) (i : Fin M) (a a' v : ℤ) (D : ℕ)
    (h : |a - a'| ≤ D) :
    vecMeas M σ {η | a + η i = v} ≤
      ENNReal.ofReal (Real.exp (D / σ)) * vecMeas M σ {η | a' + η i = v} := by sorry

end HADA
