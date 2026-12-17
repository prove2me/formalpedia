-- Prove2me | Theorems.hex_cd.hex_1b.Thm_QSpeedupDepth_proposition_7_7
-- name    : QSpeedupDepth.proposition_7_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:11.070096+00:00
-- url     : https://prove2.me/theorems/cd1b9751-18b9-5705-b09d-5d974598e3e5
-- title:
--   Proposition 7.7 (p. 27): x ∈ Good(≤r) implies D_x^(quad,r) is (m_r, Σγ_{r'}(r−r'+1)²)-spread
-- statement:
--   For every $t$-parallel $d$-round algorithm, parameters $m_1\ge\dots\ge m_d$ in $[N]$, reals $\gamma_r$, every $r\in[d]$ and $x\in\mathrm{Good}(\le r)$: $D_x^{(\mathrm{quad},r)}$ is $(m_r,\gamma)$-spread with $\gamma=\sum_{r'\in[r]}\gamma_{r'}(r-r'+1)^2$.
--
--   Differences from the source:
--   - generalization: γ_1 ≤ ⋯ ≤ γ_d in [0, 1] → arbitrary real γ; reason: not used by the proof; the source's parameters are a special case
--   - encoding: the product distribution (19) → Dquad: the law of the union of the independent samples ((r − r′ + 1)² of them from D_x^{(r′)}); reason: S ∼ (19) is the union of the sampled sets (p. 27, proof of Claim 7.6)
--   - encoding: |0⟩, unitaries U_r, measurement operator M_0 (Definition 5.3) → ParallelQueryAlg: a starting unit vector init, linear isometry equivalences U, a linear contraction M0 on (ℂ^{[N]}⊗ℂ²)^{⊗t}⊗ℂ^{anc}; indices Fin N; rounds 1-based; reason: U_1|0⟩ ranges over all unit vectors, and a measurement operator is exactly a contraction, so the class of algorithms and their states, weights and acceptance probabilities are the same
-- source:
--   arXiv:2608.19158v1, Proposition 7.7, p. 27

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
import Definitions.hex_5c.hex_0e.Def_QSpeedupDepth_Distances

set_option autoImplicit false

namespace QSpeedupDepth

/-- **Proposition 7.7** (arXiv:2608.19158v1, p. 27). For antitone `m_1 ≥ ⋯ ≥ m_d` in `[N]` and
`γ = Σ_{r' ∈ [r]} γ_{r'} (r − r' + 1)²`: `x ∈ Good(≤ r) ⟹ D_x^{(quad,r)}` is `(m_r, γ)`-spread. -/
theorem proposition_7_7 : ∀ (N t d : ℕ) (A : ParallelQueryAlg N t d) (m : ℕ → ℕ) (γ : ℕ → ℝ),
    (∀ r ∈ Finset.Icc 1 d, 1 ≤ m r ∧ m r ≤ N) →
    (∀ r₁ r₂, 1 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ d → m r₂ ≤ m r₁) →
    ∀ r ∈ Finset.Icc 1 d, ∀ x ∈ A.Good7 m γ r,
      IsSpread (A.Dquad r x) (m r) (∑ r' ∈ Finset.Icc 1 r, γ r' * ((r : ℝ) - r' + 1) ^ 2) := by sorry

end QSpeedupDepth
