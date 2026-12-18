-- Prove2me | Theorems.hex_c1.hex_72.Thm_SFHeisGap_lemma_1
-- name    : SFHeisGap.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:41.712377+00:00
-- url     : https://prove2.me/theorems/c1720179-73d8-589a-bf09-9a6f19baa804
-- title:
--   Lemma 1 (Squeezing) — $\alpha\,g(v)\in g(\mathbb D^n_s)$ for $s\in(1/r,r]$, $v\in\mathbb D^n_r$, $g(v)\ne0$
-- statement:
--   Let $r>1$, $K\in LY(r)$ a positive semidefinite $n$-qubit operator, $\psi\in LY(r)$ an eigenvector of $K$ with eigenvalue $\lambda_*>0$, $\phi$ an eigenvector of $K$ with eigenvalue $\lambda_\phi>0$ linearly independent of $\psi$, $\alpha=\lambda_\phi/\lambda_*$ and $g=f_\phi/f_\psi$ the ratio function on the open polydisk $\mathbb D^n_r=\{z\in\mathbb C^n:\|z\|_\infty<r\}$. For every $s\in(1/r,r]$ and every $v\in\mathbb D^n_r$ with $g(v)\ne0$ one has $\alpha\,g(v)\in g(\mathbb D^n_s)=\{g(z):z\in\mathbb D^n_s\}$ (13).
--
--   Differences from the source:
--   - generalization: ψ = Π*|0^n⟩, the power-method eigenvector of Eqs. (9)-(11), with eigenvalue λ* → ψ any eigenvector of K in LY(r) with eigenvalue λ* > 0; reason: Π*|0^n⟩ is such an eigenvector by Eqs. (9)-(11), so the statement specializes to the paper's; the paper's argument uses only these properties of ψ
--   - encoding: g : 𝔻^n_r → ℂ, g = f_ϕ/f_ψ → fun z => genPoly ϕ z / genPoly ψ z on (Fin n → ℂ), polydisks as sup-norm balls Metric.ball 0 s / Metric.closedBall 0 s; reason: f_ψ has no zero on 𝔻^n_r by ψ ∈ LY(r), so on every polydisk used (radius < r, or ≤ r for the open one) the Lean quotient is the paper's g; the sup norm on Fin n → ℂ makes the balls the paper's polydisks
-- source:
--   Bravyi, Gosset, Liu and Wong, Efficient quantum algorithm for Heisenberg spin systems, arXiv:2607.14401v1, Lemma 1, p. 7

import Mathlib
import Definitions.hex_4f.hex_10.Def_SFHeisGap_Basic

open Matrix
open scoped ComplexOrder

namespace SFHeisGap

/-- **Lemma 1 (Squeezing)** (arXiv:2607.14401v1, Lemma 1, p. 7). Let `r > 1`, `K` a positive
semidefinite `n`-qubit operator in `LY(r)`, `ψ ∈ LY(r)` an eigenvector of `K` with eigenvalue
`λ* > 0`, `ϕ` an eigenvector of `K` with eigenvalue `λ_ϕ > 0` linearly independent of `ψ`,
`α = λ_ϕ/λ*`, and `g = f_ϕ/f_ψ` the ratio function on the open polydisk `𝔻^n_r`
(`f_ψ` has no zero there). For every `s ∈ (1/r, r]` and every `v ∈ 𝔻^n_r` with `g(v) ≠ 0`,
`α g(v) ∈ g(𝔻^n_s)` (13), `𝔻^n_s = {z : ‖z‖_∞ < s}` the open polydisk. (`‖·‖` on `Fin n → ℂ` is
the sup norm.) -/
theorem lemma_1 {n : ℕ} (r : ℝ) (hr : 1 < r) (K : QOp n) (hK : K.PosSemidef)
    (hKLY : IsLY r (flatten K)) (ψ ϕ : Tensor n) (lstar lphi : ℝ)
    (hψ : K *ᵥ ψ = (lstar : ℂ) • ψ) (hlstar : 0 < lstar) (hψLY : IsLY r ψ)
    (hϕ : K *ᵥ ϕ = (lphi : ℂ) • ϕ) (hlphi : 0 < lphi) (hind : LinearIndependent ℂ ![ψ, ϕ]) :
    ∀ s ∈ Set.Ioc (1 / r) r, ∀ v : Fin n → ℂ, ‖v‖ < r →
      genPoly ϕ v / genPoly ψ v ≠ 0 →
        ∃ z : Fin n → ℂ, ‖z‖ < s ∧
          genPoly ϕ z / genPoly ψ z = ((lphi / lstar : ℝ) : ℂ) * (genPoly ϕ v / genPoly ψ v) := by sorry

end SFHeisGap
