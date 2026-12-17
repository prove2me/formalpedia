-- Prove2me | Theorems.hex_9b.hex_54.Thm_OpCharQT_lemma_5
-- name    : OpCharQT.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:10.920583+00:00
-- url     : https://prove2.me/theorems/9b54c2f1-85ab-5e25-8a47-a7b3b11f46ab
-- title:
--   Lemma 5: Erwins' outcomes are uniform and independent, $p(\vec\mu|\vec\zeta)=(1/4)^{\mathrm{len}\,\vec\zeta}$
-- statement:
--   Let an instance of the qubit group generator experiment with $\theta\in(0,\pi/4]$ be given in which Erwin's effects form measurements, $\sum_\mu\phi^{(r)}_\mu=\mathbb 1\otimes\mathbb 1$ for each $r$, and which satisfies Condition 1 (Eq. (8)). Then for every zero-padded setting $\vec\zeta=\vec 0_{n_1}\circ r\circ\vec 0_{n_2}\in Z$ and every outcome list $\vec\mu=\vec m_1\circ\mu\circ\vec m_2\in(\mathbb Z_2^2)^{\mathrm{len}\,\vec\zeta}$,
--   $$p(\vec\mu|\vec\zeta)=\Big(\frac14\Big)^{\mathrm{len}\,\vec\zeta}.$$
--
--   Thus every Erwin's outcome is equiprobable, the joint distribution factorizes, and every joint outcome has positive probability; this is what makes the normalized teleportation maps compose (Corollary 6).
--
--   Differences from the source:
--   - reading: Condition 1 (correlation matrices conditioned on the outcomes) → Condition 1 in the unconditional form Eq. (8), Λ^(ζ)_µ ρ̂(A_ν)(B_α) = p(µ|ζ)(C^(ζ)_µ)_να; reason: the conditioned correlation is undefined when p(µ|ζ) = 0; Eq. (8) is the form all proofs use
--   - generalization: an instance in a GPT → any linear data satisfying the measurement condition and Condition 1 (no GPT axioms); reason: the proof uses only the measurement condition and Condition 1
-- source:
--   Dmello, Xu, Renou, Gross, An operational characterization of finite-dimensional quantum theory, arXiv:2610.03694v2, Lemma 5, p. 5

import Mathlib
import Definitions.hex_2e.hex_f1.Def_OpCharQT_Basic
import Definitions.hex_99.hex_30.Def_OpCharQT_GPT
import Definitions.hex_58.hex_2d.Def_OpCharQT_Experiment

set_option autoImplicit false

namespace OpCharQT

/-- Lemma 5 (arXiv:2610.03694v2, p. 5). If Erwin's effects form measurements
(`∑_μ ϕ⁽ʳ⁾_μ = 1 ⊗ 1`) and Condition 1 holds (Eq. (8)), then for every zero-padded setting `ζ` and
every outcome list `μ⃗`, `p(μ⃗|ζ) = (1/4)^{len ζ}`. -/
theorem lemma_5 {VA W : Type*} [NormedAddCommGroup VA] [NormedSpace ℝ VA] [FiniteDimensional ℝ VA]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (I : Instance VA W) (hθ : 0 < I.θ ∧ I.θ ≤ Real.pi / 4) (hmeas : I.MeasCond)
    (hC : I.Condition1) (m₁ : List Z22) (r : Fin 3) (μ : Z22) (m₂ : List Z22) :
    I.prob (Instance.zp m₁ r μ m₂) = (1 / 4 : ℝ) ^ (Instance.zp m₁ r μ m₂).length := by sorry

end OpCharQT
