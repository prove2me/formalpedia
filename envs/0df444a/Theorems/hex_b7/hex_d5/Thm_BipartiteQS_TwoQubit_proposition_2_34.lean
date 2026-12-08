-- Prove2me | Theorems.hex_b7.hex_d5.Thm_BipartiteQS_TwoQubit_proposition_2_34
-- name    : BipartiteQS.TwoQubit.proposition_2_34
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:23:50.582343+00:00
-- url     : https://prove2.me/theorems/b7d59820-bb3f-5cf0-a482-1629fbaa863b
-- title:
--   Proposition 2.34 — for two-row $\mu,\nu$ and four-row $\lambda$ with $g_{\mu\nu\lambda}\ne0$, the Kronecker inequalities (2.78)–(2.81)
-- statement:
--   Let $\mu$ and $\nu$ be Young diagrams with at most two rows and $\lambda$ a Young diagram with at most four rows, all with the same number $k$ of boxes, such that $g_{\mu\nu\lambda}\ne0$. Then
--   $$\mu_2\ge\lambda_3+\lambda_4\ (2.78),\qquad \nu_2\ge\lambda_3+\lambda_4\ (2.79),\qquad \mu_2+\nu_2\ge\lambda_2+\lambda_3+2\lambda_4\ (2.80),\qquad |\mu_2-\nu_2|\le\min\{\lambda_1-\lambda_3,\lambda_2-\lambda_4\}\ (2.81).$$
--
--   Differences from the source:
--   - reading: "two-row diagrams", "four row diagrams" → diagrams with at most two and at most four rows (missing rows are 0); reason: Theorem 2.35's proof applies the proposition to all spectra, including those with zero entries, and the proof treats λ₄ = 0 as a four-row diagram
--   - encoding: g_{µνλ} defined by (2.2) → g_{µνλ} as the multiplicity of V_λ in V_µ ⊗ V_ν (2.8); reason: the thesis proves (2.2) ⇔ (2.8), pp. 36–37
--   - encoding: 1-based rows µ₂, λ₁, …, λ₄ → 0-based µ 1, λ 0, …, λ 3, and (2.81) evaluated in ℤ; reason: Lean indexing; the differences in (2.81) are nonnegative or compared as integers, so no instance changes
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Proposition 2.34, p. 77

import Mathlib
import Definitions.hex_82.hex_d1.Def_BipartiteQS_TwoQubit_Kronecker

set_option autoImplicit false

namespace BipartiteQS.TwoQubit

/-- **Proposition 2.34** (p. 77). Let `µ, ν` be Young frames with at most two rows and `λ` a
frame with at most four rows, all of `k` boxes, with `g_{µνλ} ≠ 0`. Then (rows `0`-based, so
`µ₂ = µ 1`, `λ₃ = λ 2`, …)
`µ₂ ≥ λ₃ + λ₄` (2.78), `ν₂ ≥ λ₃ + λ₄` (2.79), `µ₂ + ν₂ ≥ λ₂ + λ₃ + 2λ₄` (2.80) and
`|µ₂ − ν₂| ≤ min{λ₁ − λ₃, λ₂ − λ₄}` (2.81). -/
theorem proposition_2_34 {k : ℕ} (mu nu : Frame k 2) (la : Frame k 4)
    (hg : BipartiteQS.Semigroup.kron mu nu la ≠ 0) :
    la.1 2 + la.1 3 ≤ mu.1 1 ∧
    la.1 2 + la.1 3 ≤ nu.1 1 ∧
    la.1 1 + la.1 2 + 2 * la.1 3 ≤ mu.1 1 + nu.1 1 ∧
    |(mu.1 1 : ℤ) - nu.1 1| ≤ min ((la.1 0 : ℤ) - la.1 2) ((la.1 1 : ℤ) - la.1 3) := by sorry

end BipartiteQS.TwoQubit
