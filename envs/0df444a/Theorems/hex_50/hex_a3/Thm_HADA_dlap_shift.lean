-- Prove2me | Theorems.hex_50.hex_a3.Thm_HADA_dlap_shift
-- name    : HADA.dlap_shift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:53:04.945527+00:00
-- url     : https://prove2.me/theorems/50a3d5fe-a535-5b0f-a7b8-16d672200682
-- title:
--   Shift ratio of the discrete Laplace law
-- statement:
--   Let $\sigma\ge1$ and let $p_\sigma(z)\propto e^{-|z|/\sigma}$ be the discrete Laplace mass on $\mathbb Z$. For all $z,a\in\mathbb Z$,
--   $$p_\sigma(z)\le e^{|a|/\sigma}\,p_\sigma(z+a).$$
--   This is the discrete analogue of the density ratio that makes the Laplace mechanism private.
-- source:
--   Gribelyuk–Lin–Lyu–Majid–Woodruff–Yu–Zhou, Adaptive Data Analysis and Adversarial Robustness on Insertion-Deletion Streams, STOC 2027 submission #1116, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1116.pdf, Lemma 2.4 (Laplace mechanism), p.12

import Mathlib
import Definitions.hex_bd.hex_8a.Def_HADA_Defs

set_option autoImplicit false

open MeasureTheory IsRandomnessNecessaryADA.Plain

namespace HADA

/-- Shift ratio of the discrete Laplace mass. -/
theorem dlap_shift (σ : ℝ) (hσ : 1 ≤ σ) (z a : ℤ) :
    dlap σ z ≤ ENNReal.ofReal (Real.exp (|(a : ℝ)| / σ)) * dlap σ (z + a) := by sorry

end HADA
