-- Prove2me | Theorems.hex_58.hex_e2.Thm_HADA_vecMeas_isProb
-- name    : HADA.vecMeas_isProb
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:53:27.127131+00:00
-- url     : https://prove2.me/theorems/58e2e8bf-19a0-52bb-9d56-1887b9a63feb
-- title:
--   The noise-vector law is a probability measure
-- statement:
--   For $M\in\mathbb N$ and $\sigma\in\mathbb R$, the law $\nu_{M,\sigma}$ of a vector $\eta\in\mathbb Z^M$ with independent discrete Laplace coordinates (mass proportional to $e^{-|z|/\max(\sigma,1)}$) is a probability measure.
-- source:
--   Gribelyuk–Lin–Lyu–Majid–Woodruff–Yu–Zhou, Adaptive Data Analysis and Adversarial Robustness on Insertion-Deletion Streams, STOC 2027 submission #1116, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1116.pdf, Section 2, Definition 2.2 (Laplace distribution), p.12

import Mathlib
import Definitions.hex_bd.hex_8a.Def_HADA_Defs

set_option autoImplicit false

open MeasureTheory IsRandomnessNecessaryADA.Plain

namespace HADA

theorem vecMeas_isProb (M : ℕ) (σ : ℝ) : IsProbabilityMeasure (vecMeas M σ) := by sorry

end HADA
