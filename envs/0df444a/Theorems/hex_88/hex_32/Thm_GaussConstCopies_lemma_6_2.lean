-- Prove2me | Theorems.hex_88.hex_32.Thm_GaussConstCopies_lemma_6_2
-- name    : GaussConstCopies.lemma_6_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:57:50.050485+00:00
-- url     : https://prove2.me/theorems/8832e5d2-831a-5a85-b4de-633bfb94e13d
-- title:
--   Lemma 6.2 — $\mathrm{tr}[P_0\rho^{\otimes2}]\ge1-\tau$ implies $\|\rho\|_\infty\ge1-2\tau$
-- statement:
--   Let $m$ be any number of bosonic modes and $\rho$ any density operator on $H_m$, mixed states included. Write $\rho=\sum_kw_k|e_k\rangle\langle e_k|$ in its spectral decomposition, with $(e_k)$ orthonormal, $w_k\ge0$ and $\sum_kw_k=1$. Then $\mathrm{tr}[P_0\rho^{\otimes2}]=\sum_{k,l}w_kw_l\langle e_k\otimes e_l,P_0(e_k\otimes e_l)\rangle$ and $\|\rho\|_\infty=\sup_kw_k$. For every real $\tau$:
--   $$\mathrm{tr}[P_0\rho^{\otimes2}]\ge1-\tau\ \Longrightarrow\ \|\rho\|_\infty\ge1-2\tau .$$
--
--   Differences from the source:
--   - encoding: bosonic H_m = L²(ℝ^m) ≅ F_∨(ℂ^m) → Fock model ℓ²(ℕ^m), ladder operators acting on coefficient functions; reason: the Hermite-basis unitary of p. 12; nothing is truncated
--   - encoding: ker Λ for the closed operator Λ (domain: graph-norm closure of finite Fock combinations, p. 13) → kerLamB m = {Ψ ∈ ℓ²(ℕ^m × ℕ^m) : ΛΨ = 0 coefficientwise}; reason: Λ preserves total particle number; its closure is the direct sum of the finite sector blocks with maximal domain, whose kernel is exactly this set
--   - encoding: ρ ∈ S(H_m) (positive trace-class operator of trace one), tr[P₀ρ^{⊗2}] and ‖ρ‖_∞ → an orthonormal family (e_k) with weights w_k ≥ 0, Σ_k w_k = 1, tr[P₀ρ^{⊗2}] = Σ_{k,l} w_k w_l ⟨e_k⊗e_l, P₀(e_k⊗e_l)⟩ and ‖ρ‖_∞ = sup_k w_k; reason: every density operator has such a spectral decomposition (countable on separable H_m), and these are the values of the trace and operator norm
-- source:
--   Briët, Castro-Silva, Walter, Witteveen, arXiv:2610.06794v2, Lemma 6.2, p. 14

import Definitions.hex_23.hex_f5.Def_GaussConstCopies_Boson

namespace GaussConstCopies

/-- **Lemma 6.2** (arXiv:2610.06794v2, Lemma 6.2, p. 14). Let `ρ ∈ S(H_m)` be a density operator
on the `m`-mode bosonic space, written in its spectral decomposition `ρ = ∑_k w_k |e_k⟩⟨e_k|`
(`(e_k)` orthonormal, `w_k ≥ 0`, `∑_k w_k = 1`), so that
`tr[P₀ ρ^{⊗2}] = ∑_{k,l} w_k w_l ⟨e_k ⊗ e_l, P₀ (e_k ⊗ e_l)⟩` and `‖ρ‖_∞ = sup_k w_k`.
If `tr[P₀ ρ^{⊗2}] ≥ 1 − τ`, then `‖ρ‖_∞ ≥ 1 − 2τ`. -/
theorem lemma_6_2 (m : ℕ) {κ : Type*} (e : κ → FockB m) (he : Orthonormal ℂ e) (w : κ → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hsum : HasSum w 1) (τ : ℝ)
    (h : 1 - τ ≤ ∑' kl : κ × κ, w kl.1 * w kl.2 * acc (P0 m) (tensorVec (e kl.1) (e kl.2))) :
    1 - 2 * τ ≤ ⨆ k, w k := by sorry

end GaussConstCopies
