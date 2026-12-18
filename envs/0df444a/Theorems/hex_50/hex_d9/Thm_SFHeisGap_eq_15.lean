-- Prove2me | Theorems.hex_50.hex_d9.Thm_SFHeisGap_eq_15
-- name    : SFHeisGap.eq_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:43.224388+00:00
-- url     : https://prove2.me/theorems/50d97c59-35c3-5250-a7d3-e5d79d9e56c7
-- title:
--   Eq. (15) — $\alpha\Delta_t\le\Delta_s$ for the ratio function $g=f_\phi/f_\psi$
-- statement:
--   In the setting of Lemma 1 ($r>1$, $K\in LY(r)$ positive semidefinite, $\psi\in LY(r)$ an eigenvector with eigenvalue $\lambda_*>0$, $\phi$ an eigenvector with eigenvalue $\lambda_\phi>0$ linearly independent of $\psi$, $\alpha=\lambda_\phi/\lambda_*$, $g=f_\phi/f_\psi$), for all real $s,t$ with $1/r<s<t<r$: $\alpha\Delta_t\le\Delta_s$ (15), where $\Delta_s=\operatorname{diam}g(\overline{\mathbb D^n_s})$ and $\Delta_t=\operatorname{diam}g(\overline{\mathbb D^n_t})$ are the diameters of the images of the closed polydisks.
--
--   Differences from the source:
--   - generalization: ψ = Π*|0^n⟩, the power-method eigenvector of Eqs. (9)-(11), with eigenvalue λ* → ψ any eigenvector of K in LY(r) with eigenvalue λ* > 0; reason: Π*|0^n⟩ is such an eigenvector by Eqs. (9)-(11), so the statement specializes to the paper's; the paper's argument uses only these properties of ψ
--   - encoding: g : 𝔻^n_r → ℂ, g = f_ϕ/f_ψ → fun z => genPoly ϕ z / genPoly ψ z on (Fin n → ℂ), polydisks as sup-norm balls Metric.ball 0 s / Metric.closedBall 0 s; reason: f_ψ has no zero on 𝔻^n_r by ψ ∈ LY(r), so on every polydisk used (radius < r, or ≤ r for the open one) the Lean quotient is the paper's g; the sup norm on Fin n → ℂ makes the balls the paper's polydisks
-- source:
--   Bravyi, Gosset, Liu and Wong, Efficient quantum algorithm for Heisenberg spin systems, arXiv:2607.14401v1, Eq. (15) (proof of Theorem 2), p. 8

import Mathlib
import Definitions.hex_4f.hex_10.Def_SFHeisGap_Basic

open Matrix
open scoped ComplexOrder

namespace SFHeisGap

/-- **Eq. (15)** (arXiv:2607.14401v1, proof of Theorem 2, p. 8). In the setting of Lemma 1
(`r > 1`, `K ⪰ 0` in `LY(r)`, `ψ ∈ LY(r)` an eigenvector with eigenvalue `λ* > 0`, `ϕ` an
eigenvector with eigenvalue `λ_ϕ > 0` linearly independent of `ψ`, `α = λ_ϕ/λ*`, `g = f_ϕ/f_ψ`),
for all `1/r < s < t < r`: `α Δ_t ≤ Δ_s`, with `Δ_s = diam g(closed 𝔻^n_s)`,
`Δ_t = diam g(closed 𝔻^n_t)` (closed polydisks in the sup norm). -/
theorem eq_15 {n : ℕ} (r : ℝ) (hr : 1 < r) (K : QOp n) (hK : K.PosSemidef)
    (hKLY : IsLY r (flatten K)) (ψ ϕ : Tensor n) (lstar lphi : ℝ)
    (hψ : K *ᵥ ψ = (lstar : ℂ) • ψ) (hlstar : 0 < lstar) (hψLY : IsLY r ψ)
    (hϕ : K *ᵥ ϕ = (lphi : ℂ) • ϕ) (hlphi : 0 < lphi) (hind : LinearIndependent ℂ ![ψ, ϕ])
    (s t : ℝ) (hs : 1 / r < s) (hst : s < t) (htr : t < r) :
    lphi / lstar * Metric.diam ((fun z => genPoly ϕ z / genPoly ψ z) '' Metric.closedBall 0 t)
      ≤ Metric.diam ((fun z => genPoly ϕ z / genPoly ψ z) '' Metric.closedBall 0 s) := by sorry

end SFHeisGap
