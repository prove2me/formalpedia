-- Prove2me | Theorems.hex_74.hex_c3.Thm_BipartiteQS_Classical_theorem_2_23
-- name    : BipartiteQS.Classical.theorem_2_23
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:02:30.643038+00:00
-- url     : https://prove2.me/theorems/74c3a85b-d84e-5a06-979f-bda0add83ea7
-- title:
--   Theorem 2.23 (Semigroup Property) — h^{λ+λ′}_{µ+µ′,ν+ν′} ≠ 0 (corrected: the two joint frequencies share one sorting arrangement)
-- statement:
--   Let $\mu,\nu,\mu',\nu'$ be partitions with at most $d$ rows and $\lambda,\lambda'$ partitions with at most $d^2$ rows (nonincreasing zero-padded vectors). Suppose there are frequencies $f,f'$ over the pair alphabet $\mathcal A\times\mathcal A$ with marginals $(\mu,\nu)$ and $(\mu',\nu')$ respectively, and one bijection $\sigma:\mathcal A\times\mathcal A\to\{1,\dots,d^2\}$ with $f=\lambda\circ\sigma$ and $f'=\lambda'\circ\sigma$ (so $h^\lambda_{\mu\nu}\ne0$ and $h^{\lambda'}_{\mu'\nu'}\ne0$, witnessed by joint frequencies sorted in the same order). Then $h^{\lambda+\lambda'}_{\mu+\mu',\nu+\nu'}\neq0$, with row-wise addition.
--
--   As printed (hypotheses only $h^\lambda_{\mu\nu}\ne0$ and $h^{\lambda'}_{\mu'\nu'}\ne0$) the statement is false: for $d=2$, $h^{(1,1)}_{(1,1),(2)}=1$ and $h^{(1,1)}_{(2),(1,1)}=1$, but $h^{(2,2)}_{(3,1),(3,1)}=0$, since a $2\times2$ nonnegative integer matrix with row and column sums $(3,1)$ has entries $\{3,1,0,0\}$ or $\{2,1,1,0\}$.
--
--   Differences from the source:
--   - correction: h^λ_{µν} ≠ 0 and h^{λ′}_{µ′ν′} ≠ 0 → frequencies f, f′ over A × A with marginals (µ, ν), (µ′, ν′) and one bijection σ with f = λ ∘ σ, f′ = λ′ ∘ σ; reason: the printed claim fails (for d = 2, h^{(1,1)}_{(1,1),(2)} = h^{(1,1)}_{(2),(1,1)} = 1 but h^{(2,2)}_{(3,1),(3,1)} = 0); the proof pairs the i'th triples of strings, whose joint frequency is f + f′, and f + f′ = (λ + λ′) ∘ σ exactly when one arrangement σ sorts both, which is the added hypothesis
--   - encoding: partitions and row-wise addition → nonincreasing zero-padded vectors (µ, ν with d rows, λ with d² rows) added pointwise; reason: Lean convention, same instances
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Theorem 2.23, p. 60

import Definitions.hex_3b.hex_cc.Def_BipartiteQS_Classical_HCoeff

set_option autoImplicit false

namespace BipartiteQS.Classical

/-- Theorem 2.23 (Semigroup Property), arXiv:quant-ph/0604183v1, p. 60, corrected: let
`(μ, ν, λ)` and `(μ', ν', λ')` be triples of partitions (`μ, ν, μ', ν'` with at most `d` rows,
`λ, λ'` with at most `d²` rows) realized by frequencies `f`, `f'` over the pair alphabet `A × A`
(marginals `μ, ν` resp. `μ', ν'`) that are put in nonincreasing order by one common arrangement
`σ` (`f = λ ∘ σ`, `f' = λ' ∘ σ`), so `h^λ_{μν} ≠ 0` and `h^{λ'}_{μ'ν'} ≠ 0`. Then
`h^{λ+λ'}_{μ+μ',ν+ν'} ≠ 0`. Without the common arrangement the printed claim fails (see the
item's description). -/
theorem theorem_2_23 {d : ℕ} (μ ν μ' ν' : Fin d → ℕ) (lam lam' : Fin (d * d) → ℕ)
    (hμ : Antitone μ) (hν : Antitone ν) (hμ' : Antitone μ') (hν' : Antitone ν')
    (hlam : Antitone lam) (hlam' : Antitone lam')
    (f f' : Fin d × Fin d → ℕ)
    (hf : rowMarginal f = μ ∧ colMarginal f = ν)
    (hf' : rowMarginal f' = μ' ∧ colMarginal f' = ν')
    (σ : Fin d × Fin d ≃ Fin (d * d)) (hσ : ∀ a, f a = lam (σ a) ∧ f' a = lam' (σ a)) :
    hCoeff (lam + lam') (μ + μ') (ν + ν') ≠ 0 := by sorry

end BipartiteQS.Classical
