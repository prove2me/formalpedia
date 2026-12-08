-- Prove2me | Theorems.hex_83.hex_e2.Thm_KeylQIT_Capacity_eq_6_13
-- name    : KeylQIT.Capacity.eq_6_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:23:45.476801+00:00
-- url     : https://prove2.me/theorems/83e2eb3d-e067-54ad-84cb-f16b89642b04
-- title:
--   Equation (6.13) (bottleneck inequality) — C(T₂T₁, 𝔅) ≤ min{C(T₁, 𝔅), C(T₂, 𝔅)}
-- statement:
--   For channels $T_1:\mathcal A_1\to\mathcal A_2$ and $T_2:\mathcal A_2\to\mathcal A_3$ between finite dimensional observable algebras and every finite dimensional observable algebra $\mathcal B$, $$C(T_2T_1,\mathcal B)\le\min\{C(T_1,\mathcal B),C(T_2,\mathcal B)\}.$$
--
--   Notation (Keyl, Section 6.1): an observable algebra is a unital *-subalgebra $\mathcal A\subset\mathcal B(\mathbb C^d)$; a channel $T:\mathcal A_1\to\mathcal A_2$ is a unital completely positive map in the Heisenberg picture; $\|T\|_{cb}=\sup_n\|T\otimes\mathrm{Id}_n\|$ (6.1) with operator norms; for channels $T:\mathcal A_1\to\mathcal A_2$ and $S:\mathcal B_1\to\mathcal B_2$, $\Delta(T,S)=\inf_{E,D}\|ETD-S\|_{cb}$ over channels $E:\mathcal A_2\to\mathcal B_2$, $D:\mathcal B_1\to\mathcal A_1$ (6.2); $c\ge0$ is achievable if $\Delta(T^{\otimes M_j},S^{\otimes N_j})\to0$ for all sequences with $M_j\to\infty$ and $\limsup_j N_j/M_j<c$ (6.3); $C(T,S)\in[0,\infty]$ is the supremum of achievable rates, $C(T,\mathcal B)=C(T,\mathrm{Id}_{\mathcal B})$, $C_c(T)=C(T,\mathcal C_2)$, $C_q(T)=C(T,\mathcal M_2)$ (6.11), with $\mathcal M_d=\mathcal B(\mathbb C^d)$ and $\mathcal C_d=\mathcal C(\{1,\dots,d\})$ the diagonal matrices (6.4).
--
--   Differences from the source:
--   - encoding: finite dimensional observable algebra A ⊂ B(ℂ^d) (closed unital *-subalgebra, p. 11), H = ℂ^d → StarSubalgebra ℂ (Matrix ι ι ℂ) for a finite nonempty index type ι; reason: closedness is automatic in finite dimension; ι nonempty excludes only the zero space, where B(H) = {0} has no states (2.1); same instances
--   - encoding: linear map T : A → B defined on the observable algebra A → linear map Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ with IsChannel A B T (T(A) ⊆ B, completely positive on A, T(𝟙) = 𝟙); reason: every linear map on A extends to the ambient matrix algebra, and cb-norms, the channel property and tensor powers on A^{⊗M} use only the values on A; same instances
--   - encoding: capacities in [0, ∞] (C(T, B) = ∞ allowed, p. 79), limsup N_j/M_j of real ratios → values in ℝ≥0∞; the ratio N_j/M_j is computed in ℝ≥0∞; reason: M_j → ∞, so only finitely many M_j = 0 and the limsup is unchanged; same instances
--   - reading: T₂T₁, the channel T₁ followed by T₂ → T₁ : A₁ → A₂, T₂ : A₂ → A₃ and T₂T₁ = T₂ ∘ₗ T₁ : A₁ → A₃; reason: the book writes channels as maps T : A₁ → A₂ composed as functions (ETD; (6.14) expands E(T₂T₁)^{⊗M}D = (ET₂^{⊗M})T₁^{⊗M}D); the min is symmetric in T₁, T₂
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Equation (6.13) (bottleneck inequality), p. 80

import Definitions.hex_64.hex_bc.Def_KeylQIT_Capacity_Basic

open scoped ENNReal NNReal

namespace KeylQIT.Capacity

/-- Keyl, arXiv:quant-ph/0202122v1, Equation (6.13) (bottleneck inequality), p. 80:
for channels `T₁ : A₁ → A₂`, `T₂ : A₂ → A₃` (Heisenberg picture, so `T₂T₁ = T₂ ∘ T₁ : A₁ → A₃`)
and every observable algebra `𝔅`, `C(T₂T₁, 𝔅) ≤ min {C(T₁, 𝔅), C(T₂, 𝔅)}`. -/
theorem eq_6_13 {ι₁ ι₂ ι₃ κ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁] [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    [Fintype ι₃] [DecidableEq ι₃] [Nonempty ι₃] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (A₁ : ObsAlg ι₁) (A₂ : ObsAlg ι₂) (A₃ : ObsAlg ι₃)
    (T₁ : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ) (T₂ : Matrix ι₂ ι₂ ℂ →ₗ[ℂ] Matrix ι₃ ι₃ ℂ)
    (hT₁ : IsChannel A₁ A₂ T₁) (hT₂ : IsChannel A₂ A₃ T₂) (B : ObsAlg κ) :
    capacityAlg A₁ A₃ (T₂ ∘ₗ T₁) B ≤
      min (capacityAlg A₁ A₂ T₁ B) (capacityAlg A₂ A₃ T₂ B) := by sorry

end KeylQIT.Capacity
