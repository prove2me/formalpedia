-- Prove2me | Theorems.hex_d7.hex_8b.Thm_IncentInfoAcq_etaInv_finite
-- name    : IncentInfoAcq.etaInv_finite
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:26.709278+00:00
-- url     : https://prove2.me/theorems/d78b7219-e531-5d7e-95ad-bd4b71b05507
-- title:
--   Finiteness of $\eta^{-1}(1)$ (Section 3, footnote 19) — $\eta<1$ near $0$, $\eta>1$ somewhere, $0<\eta^{-1}(1)<\infty$
-- statement:
--   For every signal density $\varphi$: $\eta(0+) < 1$, i.e. $\eta < 1$ on some interval $(0,\delta)$, and $\eta(x) > 1$ for some $x > 0$. Hence $\eta^{-1}(1) = \inf\{x \ge 0 \mid \eta(x) > 1\}$ is a finite positive number.
--
--   Differences from the source:
--   - reading: η(0+) < 1 → ∃ δ > 0, η < 1 on (0, δ); reason: η is continuous at 0+ with η(0+) = 0 since ϕ is C¹ and ϕ(0) > 0; the footnote's claim is about the limit
--   - encoding: η⁻¹(1) is well-defined → 0 < etaInv ϕ 1 together with the nonemptiness of {x > 0 | η(x) > 1}; reason: the real infimum of a nonempty set bounded below by 0; positivity follows from η < 1 on (0, δ)
--   - encoding: η(x) = −xϕ′(x)/ϕ(x) for x > 0, η(x) = +∞ where ϕ(x) = 0 (Definition 1) → eta ϕ : ℝ → EReal, ⊤ where ϕ = 0, so η(0) = 0; reason: extended-real values as in Definition 1; η(0) = 0 is Appendix D's convention (p. 58) and the formula's value since ϕ(0) > 0
-- source:
--   F. Wu, Incentivizing Information Acquisition, arXiv:2410.13978v5, Section 3, footnote 19, p. 13

import Mathlib
import Definitions.hex_2b.hex_8f.Def_IncentInfoAcq_SignalDensity
import Definitions.hex_58.hex_7d.Def_IncentInfoAcq_Elasticity

namespace IncentInfoAcq

/-- **Finiteness of `η⁻¹(1)`** (Wu, *Incentivizing Information Acquisition*, arXiv:2410.13978v5,
Section 3, footnote 19, p. 13). For every signal density `ϕ`, `η(0+) < 1` (that is, `η < 1` on some
interval `(0, δ)`) and `η(x) > 1` for some `x > 0`; hence `η⁻¹(1) = inf{x ≥ 0 | η(x) > 1}` is a
finite positive number. -/
theorem etaInv_finite (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) :
    (∃ δ > 0, ∀ x ∈ Set.Ioo 0 δ, eta ϕ x < 1) ∧ (∃ x > 0, 1 < eta ϕ x) ∧ 0 < etaInv ϕ 1 := by sorry

end IncentInfoAcq
