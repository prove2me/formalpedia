-- Prove2me | Theorems.hex_6f.hex_06.Thm_CoupledMinMaxHardness_lemma_D_12
-- name    : CoupledMinMaxHardness.lemma_D_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:49.55105+00:00
-- url     : https://prove2.me/theorems/6f065609-0307-5d92-892e-03c859d89e07
-- title:
--   Lemma D.12 — with µ = η⁹, γ = η² and η below the nine printed bounds, γ + √dω ≤ ν and (η/2)ω² + √d(1+η)ω + d√dω/γ ≤ ϵ
-- statement:
--   Let $d\in\mathbb N$, $\epsilon,\nu,L>0$ and $0<\eta\le\min\big(1,L,d^{1/4},\sqrt{\nu/2},\sqrt{2dL},\frac1{L^{1/8}},\frac1{8d^2\sqrt{2L}},\frac1{2(d\sqrt{2dL})^{1/3}},\frac{\epsilon}{24d^3\sqrt{2dL}}\big)$. Let $\mu=\eta^9$, $\gamma=\eta^2$, $\ell=2d\mu(4L\sqrt d/\gamma+L+\eta)$, $\kappa=2Ld\mu/\gamma$ and $\omega=\sqrt d(\mu+\kappa+\sqrt{2\ell/\eta})$. Then $\gamma+\sqrt d\,\omega\le\nu$ and $\frac\eta2\omega^2+\sqrt d(1+\eta)\omega+\frac{d\sqrt d\,\omega}\gamma\le\epsilon$.
--
--   Differences from the source:
--   - reading: any η ≤ min(…) → 0 < η ≤ min(…); reason: η is the weight of the regularizer of p_{γ,η} and µ = η⁹ is a cubelet side, both positive; for η ≤ 0 the quantities ℓ/η and ω/γ are undefined
--   - encoding: η ≤ min(a₁, …, a₉) → nine separate hypotheses η ≤ aₖ; reason: equivalent
-- source:
--   arXiv:2411.03248v3, Lemma D.12, pp. 42-43

import Mathlib
import Definitions.hex_83.hex_eb.Def_CoupledMinMaxHardness_Sperner

set_option autoImplicit false

namespace CoupledMinMaxHardness

/-- **Lemma D.12** (Bernasconi, Castiglioni, Celli and Farina, arXiv:2411.03248v3, Lemma D.12,
pp. 42-43). "For any given d ∈ ℕ, any ϵ, ν, L > 0 and any
η ≤ min(1, L, d^{1/4}, √(ν/2), √(2dL), 1/L^{1/8}, 1/(8d²√(2L)), 1/(2(d√(2dL))^{1/3}),
ϵ/(24d³√(2dL))), let µ = η⁹, γ = η², and let ℓ, κ, and ω be defined as above. Then:
γ + √d ω ≤ ν, (η/2) ω² + √d(1 + η)ω + d√d ω/γ ≤ ϵ."

**Formalization Note** `ℓ = 2dµ(4L√d/γ + L + η)`, `κ = 2Ldµ/γ`, `ω = √d(µ + κ + √(2ℓ/η))` (p. 39).
`η > 0` (it is the regularization weight of `p_{γ,η}` and `µ = η⁹` is a side length). The minimum is
written as one bound per term; fractional powers are real powers of nonnegative numbers. -/
theorem lemma_D_12 (d : ℕ) (ε ν L η : ℝ) (hε : 0 < ε) (hν : 0 < ν) (hL : 0 < L) (hη : 0 < η)
    (h1 : η ≤ 1) (h2 : η ≤ L) (h3 : η ≤ (d : ℝ) ^ ((1 : ℝ) / 4)) (h4 : η ≤ Real.sqrt (ν / 2))
    (h5 : η ≤ Real.sqrt (2 * d * L)) (h6 : η ≤ 1 / L ^ ((1 : ℝ) / 8))
    (h7 : η ≤ 1 / (8 * (d : ℝ) ^ 2 * Real.sqrt (2 * L)))
    (h8 : η ≤ 1 / (2 * (d * Real.sqrt (2 * d * L)) ^ ((1 : ℝ) / 3)))
    (h9 : η ≤ ε / (24 * (d : ℝ) ^ 3 * Real.sqrt (2 * d * L))) :
    η ^ 2 + Real.sqrt d * omegaP d L η (η ^ 9) (η ^ 2) ≤ ν ∧
    η / 2 * omegaP d L η (η ^ 9) (η ^ 2) ^ 2 +
        Real.sqrt d * (1 + η) * omegaP d L η (η ^ 9) (η ^ 2) +
        d * Real.sqrt d * omegaP d L η (η ^ 9) (η ^ 2) / η ^ 2 ≤ ε := by sorry

end CoupledMinMaxHardness
