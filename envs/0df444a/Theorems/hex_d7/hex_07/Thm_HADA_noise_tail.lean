-- Prove2me | Theorems.hex_d7.hex_07.Thm_HADA_noise_tail
-- name    : HADA.noise_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:53:05.797526+00:00
-- url     : https://prove2.me/theorems/d707d6e4-c1a1-5064-9de8-28d105daa651
-- title:
--   Union bound for the noise magnitudes
-- statement:
--   Let $\sigma\ge1$ and $s\ge0$. Under the seed law on $(\mathbb Z^M)^C$, the probability that some coordinate has magnitude larger than $s$ is at most
--   $$|C|\cdot M\cdot 2e^{-s/\sigma}.$$
-- source:
--   Gribelyuk–Lin–Lyu–Majid–Woodruff–Yu–Zhou, Adaptive Data Analysis and Adversarial Robustness on Insertion-Deletion Streams, STOC 2027 submission #1116, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1116.pdf, Proof of Theorem 3.7, p.25 (union bound over all noise draws)

import Mathlib
import Definitions.hex_bd.hex_8a.Def_HADA_Defs

set_option autoImplicit false

open MeasureTheory IsRandomnessNecessaryADA.Plain

namespace HADA

/-- **Noise tail** (union bound over all coordinates). -/
theorem noise_tail (C : Type) [Fintype C] (M : ℕ) (σ : ℝ) (hσ : 1 ≤ σ) (s : ℝ) (hs : 0 ≤ s) :
    noiseMeas C M σ {ω | ∃ c i, s < |(ω c i : ℝ)|} ≤
      ENNReal.ofReal (Fintype.card C * M * (2 * Real.exp (-s / σ))) := by sorry

end HADA
