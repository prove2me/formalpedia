-- Prove2me | Theorems.hex_61.hex_c7.Thm_KeylQIT_Capacity_eq_6_47
-- name    : KeylQIT.Capacity.eq_6_47
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:23:34.065509+00:00
-- url     : https://prove2.me/theorems/61c72798-7c88-5433-8963-cbbae615574e
-- title:
--   Equation (6.47) (transposition bound) — C_q(T) ≤ C_θ(T) = log₂ ‖TΘ‖_cb
-- statement:
--   Let $T:\mathcal A_1\to\mathcal A_2$ be a channel between finite dimensional observable algebras $\mathcal A_1\subset\mathcal B(\mathbb C^{\iota_1})$, $\mathcal A_2\subset\mathcal B(\mathbb C^{\iota_2})$, where the transposition $\Theta$ of $\mathcal B(\mathbb C^{\iota_1})$ (in the canonical basis) maps $\mathcal A_1$ into itself; in particular $T$ may be any channel $\mathcal B(\mathcal H)\to\mathcal B(\mathcal H)$. Then $$C_q(T)\le C_\theta(T)=\log_2\|T\Theta\|_{cb},$$ the cb-norm of $T\Theta$ being taken on $\mathcal A_1$.
--
--   Notation (Keyl, Section 6.1): an observable algebra is a unital *-subalgebra $\mathcal A\subset\mathcal B(\mathbb C^d)$; a channel $T:\mathcal A_1\to\mathcal A_2$ is a unital completely positive map in the Heisenberg picture; $\|T\|_{cb}=\sup_n\|T\otimes\mathrm{Id}_n\|$ (6.1) with operator norms; for channels $T:\mathcal A_1\to\mathcal A_2$ and $S:\mathcal B_1\to\mathcal B_2$, $\Delta(T,S)=\inf_{E,D}\|ETD-S\|_{cb}$ over channels $E:\mathcal A_2\to\mathcal B_2$, $D:\mathcal B_1\to\mathcal A_1$ (6.2); $c\ge0$ is achievable if $\Delta(T^{\otimes M_j},S^{\otimes N_j})\to0$ for all sequences with $M_j\to\infty$ and $\limsup_j N_j/M_j<c$ (6.3); $C(T,S)\in[0,\infty]$ is the supremum of achievable rates, $C(T,\mathcal B)=C(T,\mathrm{Id}_{\mathcal B})$, $C_c(T)=C(T,\mathcal C_2)$, $C_q(T)=C(T,\mathcal M_2)$ (6.11), with $\mathcal M_d=\mathcal B(\mathbb C^d)$ and $\mathcal C_d=\mathcal C(\{1,\dots,d\})$ the diagonal matrices (6.4).
--
--   Differences from the source:
--   - generalization: T : B(H) → B(H), the setting of Section 6.3 (p. 87), with Θ the transposition on B(ℂ^d) → T : A₁ → A₂ a channel between arbitrary finite dimensional observable algebras with A₁ ⊆ B(ℂ^ι₁) mapped into itself by the transposition Θ of B(ℂ^ι₁); A₂ arbitrary; ‖TΘ‖_cb on A₁; reason: TΘ is defined exactly when Θ maps the output algebra into itself; A₁ = A₂ = B(ℂ^d) is the book's case, and the classical case (Θ = Id on C_d) is the one the book applies (6.47) to on p. 89; the proof of (6.48)–(6.51) uses only that Θ D Θ is a channel
--   - reading: (6.47) writes ‖TΘ‖_cb, the proof (6.48)–(6.51) ‖ΘT‖_cb → ‖T ∘ Θ‖_cb, Θ the transposition on the output algebra A₁ (the domain of T in the Heisenberg picture); reason: the printed (6.47) is formalized; for T : B(H₁) → B(H₂), ΘTΘ = T̄ (entrywise conjugate) and entrywise conjugation is isometric on every B(ℂⁿ) ⊗ B(H), so ‖ΘT‖_cb = ‖TΘ‖_cb
--   - encoding: finite dimensional observable algebra A ⊂ B(ℂ^d) (closed unital *-subalgebra, p. 11), H = ℂ^d → StarSubalgebra ℂ (Matrix ι ι ℂ) for a finite nonempty index type ι; reason: closedness is automatic in finite dimension; ι nonempty excludes only the zero space, where B(H) = {0} has no states (2.1); same instances
--   - encoding: linear map T : A → B defined on the observable algebra A → linear map Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ with IsChannel A B T (T(A) ⊆ B, completely positive on A, T(𝟙) = 𝟙); reason: every linear map on A extends to the ambient matrix algebra, and cb-norms, the channel property and tensor powers on A^{⊗M} use only the values on A; same instances
--   - encoding: capacities in [0, ∞] (C(T, B) = ∞ allowed, p. 79), limsup N_j/M_j of real ratios → values in ℝ≥0∞; the ratio N_j/M_j is computed in ℝ≥0∞; reason: M_j → ∞, so only finitely many M_j = 0 and the limsup is unchanged; same instances
--   - encoding: log₂ ‖TΘ‖_cb → log2E (cbNorm A₁ (T ∘ₗ transposition ι₁)), log2E ∞ = ∞, arguments below 1 clipped to 0; reason: ‖TΘ‖_cb ≥ ‖TΘ(𝟙)‖ = 1 for a channel and is finite in finite dimension, so the clipping and the ∞ case never occur; same instances
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Equation (6.47) (transposition bound), p. 88

import Definitions.hex_64.hex_bc.Def_KeylQIT_Capacity_Basic

open scoped Matrix ENNReal NNReal

namespace KeylQIT.Capacity

/-- Keyl, arXiv:quant-ph/0202122v1, Equation (6.47) (transposition bound), p. 88:
for every channel `T : A₁ → A₂` (Heisenberg picture, unital completely positive) whose output
algebra `A₁ ⊆ B(ℂ^ι₁)` is invariant under the transposition `Θ` of `B(ℂ^ι₁)` (in particular every
channel `T : B(ℂ^ι₁) → B(ℂ^ι₂)`), `C_q(T) ≤ C_θ(T) = log₂ ‖TΘ‖_cb`. -/
theorem eq_6_47 {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁] [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    (A₁ : ObsAlg ι₁) (A₂ : ObsAlg ι₂) (hA₁ : ∀ X ∈ A₁, Xᵀ ∈ A₁)
    (T : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ) (hT : IsChannel A₁ A₂ T) :
    quantumCapacity A₁ A₂ T ≤ thetaCapacity A₁ T := by sorry

end KeylQIT.Capacity
