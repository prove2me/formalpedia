-- Prove2me | Theorems.hex_6d.hex_71.Thm_HADA_anchor_uniform
-- name    : HADA.anchor_uniform
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:44:44.477357+00:00
-- url     : https://prove2.me/theorems/6d71883d-ed5b-54e4-b721-85e0f3e346b6
-- title:
--   Uniform anchor weights are accurate
-- statement:
--   Let $r\ge1$, $\tau>0$, $u$ in the capped simplex with $R(u)\le(\tau/512)^2$, values $v_i\in[0,1]$ and $m\in\mathbb R$ with $|\sum_iu_iv_i-m|\le\tau/64$. Then
--   $$\Big|\frac1r\sum_iv_i-m\Big|\le\frac\tau{32}.$$
-- source:
--   Gribelyuk–Lin–Lyu–Majid–Woodruff–Yu–Zhou, Adaptive Data Analysis and Adversarial Robustness on Insertion-Deletion Streams, STOC 2027 submission #1116, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1116.pdf, Proof of Proposition 3.2, part (2), p.19

import Mathlib
import Definitions.hex_f3.hex_66.Def_IsRandomnessNecessaryADA_Plain_Protocol
import Definitions.hex_8b.hex_ca.Def_ContinualCounting_IsApproxDP
import Definitions.hex_1e.hex_43.Def_PrivLearn_Generic_Privacy
import Definitions.hex_b7.hex_61.Def_NondualOpt_cappedSimplex
import Definitions.hex_8b.hex_54.Def_HierADA_penalty

set_option autoImplicit false

open MeasureTheory IsRandomnessNecessaryADA.Plain

namespace HADA

/-- The anchor (Proposition 3.2, part 2): near-uniform accurate reference weights make the uniform
weights accurate. -/
theorem anchor_uniform (r : ℕ) (hr : 1 ≤ r) (τ : ℝ) (hτ : 0 < τ) (u : Fin r → ℝ)
    (hu : u ∈ NondualOpt.cappedSimplex r 8) (hR : HierADA.penalty r u ≤ (τ / 512) ^ 2)
    (v : Fin r → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) (m : ℝ)
    (h : |∑ i, u i * v i - m| ≤ τ / 64) :
    |∑ i, (1 / (r : ℝ)) * v i - m| ≤ τ / 32 := by sorry

end HADA
