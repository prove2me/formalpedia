-- Prove2me | Theorems.hex_98.hex_c8.Thm_CoherentZThreshold_lemma_5
-- name    : CoherentZThreshold.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:49.028031+00:00
-- url     : https://prove2.me/theorems/98c89ffa-b45f-5b73-9871-7084b6ea1ab7
-- title:
--   Lemma 5: the factorization $g_{\alpha,\beta}=C_\mu\,\Xi_{\alpha|\mu}$, $\mu=\alpha+\beta$
-- statement:
--   Fix a CSS code and angles $\theta\in(-\pi/4,\pi/4)^n$. For all $\alpha,\beta\in\mathbb F_2^k$ and $\mathbf x\in\mathbb F_2^{m_X}$, $g_{\alpha,\beta}(\mathbf x)=C_\mu(\mathbf x)\,\Xi_{\alpha|\mu}(\mathbf x)$ with $\mu=\alpha+\beta$ (106).
--
--   Differences from the source:
--   - encoding: a CSS code of Sec. II B with fixed logical matrices $O_X,O_Z$ → `CSSCode n mX mZ k`, bundling $H_X,H_Z,O_X,O_Z$ with full row rank, $H_ZH_X^\top=0$, (5) and (7)–(9); reason: the standing assumptions of Sec. II B as structure fields; the same codes
-- source:
--   Tamiya, Koashi, Proof of a positive coherent-error threshold for topological quantum codes, arXiv:2609.20708v1, Lemma 5, p. 11

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology

namespace CoherentZThreshold

/-- **Lemma 5** (Eq. (106), p. 11). For all `α, β ∈ 𝔽₂^k` and `x ∈ 𝔽₂^{m_X}`,
`g_{α,β}(x) = C_µ(x) Ξ_{α|µ}(x)` with `µ = α + β`. -/
theorem lemma_5 {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (hθ : ∀ j, |θ j| < Real.pi / 4) :
    ∀ (α β : F2Vec k) (x : F2Vec mX),
      gConv C θ α β x = (Cmu C θ (α + β) x : ℂ) * Xi C θ α (α + β) x := by sorry

end CoherentZThreshold
