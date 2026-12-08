-- Prove2me | Theorems.hex_8a.hex_8e.Thm_KeylQIT_Capacity_eq_6_6
-- name    : KeylQIT.Capacity.eq_6_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:23:35.427501+00:00
-- url     : https://prove2.me/theorems/8a8e9f51-ecc1-569e-9c36-8e0ab3ed8fe2
-- title:
--   Equation (6.6) (two step coding inequality) — C(T₃, T₁) ≥ C(T₂, T₁) C(T₃, T₂)
-- statement:
--   For three channels $T_1:\mathcal B_1\to\mathcal B_2$, $T_2:\mathcal C_1\to\mathcal C_2$, $T_3:\mathcal A_1\to\mathcal A_2$ between arbitrary finite dimensional observable algebras, the generalized capacities satisfy
--   $$C(T_3,T_1)\ge C(T_2,T_1)\,C(T_3,T_2).$$
--
--   Notation (Keyl, Section 6.1): an observable algebra is a unital *-subalgebra $\mathcal A\subset\mathcal B(\mathbb C^d)$; a channel $T:\mathcal A_1\to\mathcal A_2$ is a unital completely positive map in the Heisenberg picture; $\|T\|_{cb}=\sup_n\|T\otimes\mathrm{Id}_n\|$ (6.1) with operator norms; for channels $T:\mathcal A_1\to\mathcal A_2$ and $S:\mathcal B_1\to\mathcal B_2$, $\Delta(T,S)=\inf_{E,D}\|ETD-S\|_{cb}$ over channels $E:\mathcal A_2\to\mathcal B_2$, $D:\mathcal B_1\to\mathcal A_1$ (6.2); $c\ge0$ is achievable if $\Delta(T^{\otimes M_j},S^{\otimes N_j})\to0$ for all sequences with $M_j\to\infty$ and $\limsup_j N_j/M_j<c$ (6.3); $C(T,S)\in[0,\infty]$ is the supremum of achievable rates, $C(T,\mathcal B)=C(T,\mathrm{Id}_{\mathcal B})$, $C_c(T)=C(T,\mathcal C_2)$, $C_q(T)=C(T,\mathcal M_2)$ (6.11), with $\mathcal M_d=\mathcal B(\mathbb C^d)$ and $\mathcal C_d=\mathcal C(\{1,\dots,d\})$ the diagonal matrices (6.4).
--
--   Differences from the source:
--   - encoding: finite dimensional observable algebra A ⊂ B(ℂ^d) (closed unital *-subalgebra, p. 11), H = ℂ^d → StarSubalgebra ℂ (Matrix ι ι ℂ) for a finite nonempty index type ι; reason: closedness is automatic in finite dimension; ι nonempty excludes only the zero space, where B(H) = {0} has no states (2.1); same instances
--   - encoding: linear map T : A → B defined on the observable algebra A → linear map Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ with IsChannel A B T (T(A) ⊆ B, completely positive on A, T(𝟙) = 𝟙); reason: every linear map on A extends to the ambient matrix algebra, and cb-norms, the channel property and tensor powers on A^{⊗M} use only the values on A; same instances
--   - encoding: capacities in [0, ∞] (C(T, B) = ∞ allowed, p. 79), limsup N_j/M_j of real ratios → values in ℝ≥0∞; the ratio N_j/M_j is computed in ℝ≥0∞; reason: M_j → ∞, so only finitely many M_j = 0 and the limsup is unchanged; same instances
--   - reading: product C(T₂, T₁) C(T₃, T₂) of values in [0, ∞] (the book allows C = ∞ but does not define 0 · ∞) → product in ℝ≥0∞ with 0 · ∞ = 0 and a · ∞ = ∞ for a > 0; reason: the standard extended convention; when a factor is 0 the inequality is trivially true and the book's proof (c₁c₂ achievable for achievable c₁, c₂) gives exactly the ℝ≥0∞ statement otherwise
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Equation (6.6) (two step coding inequality), p. 80

import Definitions.hex_64.hex_bc.Def_KeylQIT_Capacity_Basic

open scoped ENNReal NNReal

namespace KeylQIT.Capacity

/-- Keyl, arXiv:quant-ph/0202122v1, Equation (6.6) (two step coding inequality), p. 80:
for channels `T₁ : B₁ → B₂`, `T₂ : C₁ → C₂`, `T₃ : A₁ → A₂` between arbitrary finite
dimensional observable algebras, `C(T₃, T₁) ≥ C(T₂, T₁) C(T₃, T₂)` (product in `[0, ∞]`,
`0 · ∞ = 0`). -/
theorem eq_6_6 {ι₁ ι₂ κ₁ κ₂ μ₁ μ₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁] [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    [Fintype κ₁] [DecidableEq κ₁] [Nonempty κ₁] [Fintype κ₂] [DecidableEq κ₂] [Nonempty κ₂]
    [Fintype μ₁] [DecidableEq μ₁] [Nonempty μ₁] [Fintype μ₂] [DecidableEq μ₂] [Nonempty μ₂]
    (B₁ : ObsAlg κ₁) (B₂ : ObsAlg κ₂) (T₁ : Matrix κ₁ κ₁ ℂ →ₗ[ℂ] Matrix κ₂ κ₂ ℂ)
    (C₁ : ObsAlg μ₁) (C₂ : ObsAlg μ₂) (T₂ : Matrix μ₁ μ₁ ℂ →ₗ[ℂ] Matrix μ₂ μ₂ ℂ)
    (A₁ : ObsAlg ι₁) (A₂ : ObsAlg ι₂) (T₃ : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ)
    (hT₁ : IsChannel B₁ B₂ T₁) (hT₂ : IsChannel C₁ C₂ T₂) (hT₃ : IsChannel A₁ A₂ T₃) :
    capacity C₁ C₂ T₂ B₁ B₂ T₁ * capacity A₁ A₂ T₃ C₁ C₂ T₂ ≤
      capacity A₁ A₂ T₃ B₁ B₂ T₁ := by sorry

end KeylQIT.Capacity
