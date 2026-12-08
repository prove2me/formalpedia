-- Prove2me | Theorems.hex_72.hex_98.Thm_SchmidtNonAdd_eq_18
-- name    : SchmidtNonAdd.eq_18
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:04.48732+00:00
-- url     : https://prove2.me/theorems/72988d0f-20c7-5722-9590-f49f3b5b9ac0
-- title:
--   Eq. (18) — $\|\omega_\alpha^{\otimes n}\|_{\ell_1}+1=(1+\alpha)^n\le r_c(\omega_\alpha^{\otimes n})$
-- statement:
--   Let $0\le\alpha\le1$, $\omega_\alpha=\frac{1-\alpha}2I+\alpha\varphi_2$ and $n\in\mathbb N$. Then
--   $$\|\omega_\alpha^{\otimes n}\|_{\ell_1}+1=(1+\alpha)^n\qquad\text{and}\qquad r_c(\omega_\alpha^{\otimes n})\ge(1+\alpha)^n.$$
--
--   Differences from the source:
--   - generalization: applied to ω_α^{⊗n} in the setting 0 < α, n ∈ ℕ → every 0 ≤ α ≤ 1 and every n : ℕ, including α = 0 and n = 0; reason: the identity and the bound hold there too (both sides equal 1 at n = 0; ω_0 is diagonal); the source's cases are included; α ≤ 1 is the range where ω_α is a state
--   - encoding: minimum over pure-state ensembles {p_i, |ψ_i⟩} of max_i r(ψ_i) (Eqs. (2), (9)) → least k with ρ = Σ_a |v_a⟩⟨v_a| for a finite family of unnormalized vectors v_a, each of rank ≤ k (sInf over ℕ); reason: v_a = √p_a ψ_a; finite ensembles suffice (Carathéodory); the set is nonempty for every state, so the value is the same
-- source:
--   Q. Yue and E. Chitambar, The Zero-error Entanglement Cost is Highly Non-Additive, arXiv:1808.10516v1, Eq. (18) (p. 4), p. 4 (PDF p. 4)

import Mathlib
import Definitions.hex_a3.hex_ad.Def_SchmidtNonAdd_Coherence

open Filter Topology
open scoped Matrix ComplexOrder

noncomputable section

namespace SchmidtNonAdd

/-- arXiv:1808.10516v1, Eq. (18) (p. 4): for `0 ≤ α ≤ 1` and every `n`,
`‖ω_α^{⊗n}‖_ℓ1 + 1 = (1 + α)^n` and `r_c(ω_α^{⊗n}) ≥ (1 + α)^n`. -/
theorem eq_18 (n : ℕ) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    l1Norm (tensorPow (omega α) n) + 1 = (1 + α) ^ n ∧
      (coherenceNumber (tensorPow (omega α) n) : ℝ) ≥ (1 + α) ^ n := by sorry

end SchmidtNonAdd
