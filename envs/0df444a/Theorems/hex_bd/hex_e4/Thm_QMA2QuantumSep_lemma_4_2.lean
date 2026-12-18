-- Prove2me | Theorems.hex_bd.hex_e4.Thm_QMA2QuantumSep_lemma_4_2
-- name    : QMA2QuantumSep.lemma_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:56:33.670146+00:00
-- url     : https://prove2.me/theorems/bde42777-3458-5433-b8ba-8e5317215372
-- title:
--   Lemma 4.2: $J_{\pi,\sigma}(\Pi^-_d)$ and $J_{\pi,\sigma}(\Pi^+_d)$ are one polynomial of degree $\le4t$ at $d$ and $-d$
-- statement:
--   Fix $t\ge1$ and $\pi,\sigma\in S_t$. There is a polynomial $q_{\pi,\sigma}\in\mathbb R[x]$ of degree at most $4t$ such that
--   $$q_{\pi,\sigma}(d)=J_{\pi,\sigma}(\Pi^-_d)\quad\text{for every integer }d\ge4,\qquad q_{\pi,\sigma}(-d)=J_{\pi,\sigma}(\Pi^+_d)\quad\text{for every integer }d\ge1,$$
--   where $J_{\pi,\sigma}(P)=\operatorname{tr}[P^{\otimes t}(R^A_\pi\otimes R^B_\sigma)]$, $A=B=(\mathbb C^d)^{\otimes2}$, and $\Pi^-_d=\Pi^{d,4}_{\mathrm{anti}}$, $\Pi^+_d=\Pi^{d,4}_{\mathrm{sym}}$ act across $(12\,|\,34)$.
--
--   Differences from the source:
--   - encoding: J_{π,σ}(P) a trace (a real number for Π^±_d) and q_{π,σ}(d) ∈ ℝ → jInv π σ P ∈ ℂ (explicit basis sum of the trace) and the real value of q coerced to ℂ; reason: the trace is complex-valued in general; equality in ℂ with a real left side is the printed equality
-- source:
--   Bostanci et al., arXiv:2609.02865v1, Lemma 4.2, p. 12

import Mathlib
import Definitions.hex_f4.hex_e7.Def_QMA2QuantumSep_Projectors

set_option autoImplicit false

namespace QMA2QuantumSep

/-- Lemma 4.2 (arXiv:2609.02865v1, p. 12). Fix `t ≥ 1` and `π, σ ∈ S_t`. There is a polynomial
`q_{π,σ} ∈ ℝ[x]` of degree at most `4t` such that `q_{π,σ}(d) = J_{π,σ}(Π⁻_d)` for every integer
`d ≥ 4`, and `q_{π,σ}(−d) = J_{π,σ}(Π⁺_d)` for every integer `d ≥ 1`, where
`J_{π,σ}(P) = tr[P^{⊗t}(R^A_π ⊗ R^B_σ)]` with `A = B = (ℂ^d)^{⊗2}` and `Π^±_d` taken across `(12 | 34)`. -/
theorem lemma_4_2 (t : ℕ) (ht : 1 ≤ t) (π σ : Equiv.Perm (Fin t)) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ 4 * t ∧
      (∀ d : ℕ, 4 ≤ d → ((q.eval (d : ℝ) : ℝ) : ℂ) = jInv π σ (piMinus d)) ∧
      (∀ d : ℕ, 1 ≤ d → ((q.eval (-(d : ℝ)) : ℝ) : ℂ) = jInv π σ (piPlus d)) := by sorry

end QMA2QuantumSep
