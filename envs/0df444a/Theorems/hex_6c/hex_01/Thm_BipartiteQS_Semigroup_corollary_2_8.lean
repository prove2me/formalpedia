-- Prove2me | Theorems.hex_6c.hex_01.Thm_BipartiteQS_Semigroup_corollary_2_8
-- name    : BipartiteQS.Semigroup.corollary_2_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:02:28.859737+00:00
-- url     : https://prove2.me/theorems/6c01e7b2-ae6f-5ba1-b5c9-2101c73f6c8d
-- title:
--   Corollary 2.8 — $g_{\lambda\mu\nu}\ne0$ implies $H(\bar\lambda)\le H(\bar\mu)+H(\bar\nu)$
-- statement:
--   Let $\lambda,\mu,\nu\vdash k$. If the Kronecker coefficient $g_{\lambda\mu\nu}\ne0$ (i.e. $V_\lambda$ occurs in $V_\mu\otimes V_\nu$), then $H(\bar\lambda)\le H(\bar\mu)+H(\bar\nu)$, where $H(\bar\lambda)=-\sum_i\bar\lambda_i\log_2\bar\lambda_i$ is the Shannon entropy of $\bar\lambda=\lambda/k$.
--
--   Differences from the source:
--   - reading: g_{λµν} ≠ 0 → kron µ ν λ ≠ 0: V_λ occurs in V_µ ⊗ V_ν; reason: the proof (p. 40) reads g_{λµν} through (2.8) as the multiplicity of V_λ in V_µ ⊗ V_ν (dim V_{Nλ} ≤ dim V_{Nµ} dim V_{Nν}); g is symmetric in its indices (p. 37)
--   - encoding: λ, µ, ν ⊢ k; log base 2 → frames with r₁, r₂, r₃ rows (any r), padded with zero rows; Real.logb 2 with 0 log 0 = 0; reason: every partition of k is a Frame k r for r ≥ its length; zero rows contribute 0
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Corollary 2.8, p. 39

import Mathlib
import Definitions.hex_86.hex_cb.Def_BipartiteQS_Semigroup_Coefficients

set_option autoImplicit false

namespace BipartiteQS.Semigroup

/-- **Corollary 2.8** (p. 39). Let `λ, µ, ν ⊢ k`. If the Kronecker coefficient is nonzero
(`V_λ ⊂ V_µ ⊗ V_ν`), then `H(λ̄) ≤ H(µ̄) + H(ν̄)`, where `H(λ̄) = -∑ᵢ λ̄ᵢ log₂ λ̄ᵢ` is the Shannon
entropy of `λ̄ = λ/k`. -/
theorem corollary_2_8 {k r₁ r₂ r₃ : ℕ} (mu : Frame k r₁) (nu : Frame k r₂) (la : Frame k r₃)
    (h : kron mu nu la ≠ 0) :
    frameEntropy la ≤ frameEntropy mu + frameEntropy nu := by sorry

end BipartiteQS.Semigroup
