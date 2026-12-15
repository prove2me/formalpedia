-- Prove2me | Theorems.hex_64.hex_00.Thm_RegChannelRenyi_lemma_3_15
-- name    : RegChannelRenyi.lemma_3_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:15:48.350187+00:00
-- url     : https://prove2.me/theorems/6400fb79-ca57-5afc-abb2-4780f199f14b
-- title:
--   Lemma 3.15: for densities κ > 0 a.e. and ω, ∫κf_s → 0 implies ∫ωf_s → 0 as s ↓ 0
-- statement:
--   Let $\kappa$ and $\omega$ be probability densities on $\mathbb R$ with $\kappa>0$ almost everywhere. For measurable functions $f_s:\mathbb R\to[0,1]$ ($s>0$), $\lim_{s\downarrow0}\int\kappa(t)f_s(t)\,dt=0$ implies $\lim_{s\downarrow0}\int\omega(t)f_s(t)\,dt=0$ (120).
--
--   Differences from the source:
--   - encoding: probability density → measurable, nonnegative, Lebesgue integrable, integral one; reason: standard definition
--   - reading: measurable functions f_s : ℝ → [0,1] → f s measurable with values in [0,1] for every s > 0; reason: only s ↓ 0 matters; the family is indexed by s > 0
-- source:
--   Schmitt and Sutter, arXiv:2609.29885v1, Lemma 3.15, p. 12

import Mathlib
import Definitions.hex_2c.hex_8d.Def_RegChannelRenyi_Variational

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology

noncomputable section

namespace RegChannelRenyi

/-- Lemma 3.15 (arXiv:2609.29885v1, p. 12): let `κ, ω` be probability densities on `ℝ` with
`κ > 0` almost everywhere; for measurable `f_s : ℝ → [0,1]`,
`lim_{s↓0} ∫ κ f_s = 0 ⟹ lim_{s↓0} ∫ ω f_s = 0` (120). -/
theorem lemma_3_15 (κ ω : ℝ → ℝ) (hκ : IsProbDensity κ) (hω : IsProbDensity ω)
    (hκpos : ∀ᵐ t, 0 < κ t) (f : ℝ → ℝ → ℝ) (hfm : ∀ s, 0 < s → Measurable (f s))
    (hf01 : ∀ s, 0 < s → ∀ t, 0 ≤ f s t ∧ f s t ≤ 1)
    (h : Tendsto (fun s => ∫ t, κ t * f s t) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s => ∫ t, ω t * f s t) (𝓝[>] 0) (𝓝 0) := by sorry

end RegChannelRenyi
