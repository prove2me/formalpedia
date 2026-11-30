-- Prove2me | Theorems.hex_8e.hex_55.Thm_HADA_noiseMeas_isProb
-- name    : HADA.noiseMeas_isProb
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:53:35.283759+00:00
-- url     : https://prove2.me/theorems/8e553dd8-1529-48ae-bbe8-45338ec752b4
-- title:
--   The seed law is a probability measure
-- statement:
--   For a finite set $C$ of components, the product law on $(\mathbb Z^M)^C$ that gives every component an independent noise vector with law $\nu_{M,\sigma}$ is a probability measure.
-- source:
--   Gribelyuk–Lin–Lyu–Majid–Woodruff–Yu–Zhou, Adaptive Data Analysis and Adversarial Robustness on Insertion-Deletion Streams, STOC 2027 submission #1116, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1116.pdf, Proof of Theorem 3.7, p.25 ("assign independent randomness to all potential phases and numerical releases in advance")

import Mathlib
import Definitions.hex_bd.hex_8a.Def_HADA_Defs

set_option autoImplicit false

open MeasureTheory IsRandomnessNecessaryADA.Plain

namespace HADA

theorem noiseMeas_isProb (C : Type) [Fintype C] (M : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (noiseMeas C M σ) := by sorry

end HADA
