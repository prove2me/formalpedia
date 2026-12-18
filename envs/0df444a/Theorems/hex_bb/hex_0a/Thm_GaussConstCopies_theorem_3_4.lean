-- Prove2me | Theorems.hex_bb.hex_0a.Thm_GaussConstCopies_theorem_3_4
-- name    : GaussConstCopies.theorem_3_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:59:46.299794+00:00
-- url     : https://prove2.me/theorems/bb0ab2e4-7749-5837-94f1-0d2c35c71854
-- title:
--   Theorem 3.4 — robust property testing from a spectral gap: $p(\psi)\ge1-\tau\Rightarrow F_G(\psi)^2\ge1-C_\alpha\tau$, $C_\alpha=1/(1-\tfrac32\alpha)$
-- statement:
--   **Robust property testing from spectral gap.** Let $H$ be any Hilbert space and $P$ an orthogonal projection on $H\otimes H$ that commutes with the swap. Assume $G=\{\psi:p(\psi)=1\}\neq\emptyset$ (standing assumption of Section 3) and set $S=\tfrac13(P_{12}+P_{13}+P_{23})$. Suppose $\mathrm{spec}(S)\subseteq[0,\alpha]\cup\{1\}$ for some $\alpha\in[0,2/3)$, and let $C_\alpha=1/(1-\tfrac32\alpha)$. Then for every pure state $\psi$:
--
--   - **(a)** if $p(\psi)>\tfrac32\alpha$, then $\arccos F_G(\psi)\le\tfrac12\arcsin\sqrt{C_\alpha(1-p(\psi))}$;
--   - **(b)** for all $\tau\ge0$: $p(\psi)\ge1-\tau\Rightarrow F_G(\psi)^2\ge1-C_\alpha\tau$;
--   - **(c)** there is $\phi\in G$ for which (a) and (b) hold with $|\langle\phi|\psi\rangle|$ in place of $F_G(\psi)$, one $\phi$ for all $\tau$.
--
--   Differences from the source:
--   - encoding: H an arbitrary (possibly infinite-dimensional) Hilbert space → ℓ²(ι) for an arbitrary index type ι, with H⊗H = ℓ²(ι×ι) and H^{⊗3} = ℓ²(ι×ι×ι); reason: every Hilbert space is unitarily equivalent to ℓ² of an orthonormal basis, and ℓ²(α)⊗ℓ²(β) = ℓ²(α×β)
--   - encoding: pure states ψ ∈ P(H) → unit vectors ψ (‖ψ‖ = 1); reason: every quantity in the statement is invariant under a global phase, so it depends only on the ray
--   - encoding: P commutes with the swap operator → P (swapVec Φ) = swapVec (P Φ) for every Φ; reason: the same identity, with the swap written as the relabelling (i, j) ↦ (j, i)
--   - encoding: P_ab acts as P on copies a, b and as the identity on the third → ThreeCopyLift P: operators with P_ab(u_ab ⊗ v_c) = (P u)_ab ⊗ v_c for all u ∈ H⊗H, v ∈ H; reason: elementary tensors are total, so these identities determine each bounded P_ab, and P ⊗ I (relabelled) satisfies them
--   - encoding: spec(S) ⊆ [0, α] ∪ {1} → spectrum ℂ S ⊆ ofReal''[0, α] ∪ {1} (gapSet); reason: the complex spectrum of the bounded operator; S is self-adjoint, so this is the same condition
--   - reading: 'for each ψ there exists ϕ ∈ G such that the stated bounds hold' → ∃ ϕ ∈ G before ∀ τ: one ϕ satisfies the arccos bound and the fidelity bound for every τ ≥ 0; reason: the strongest reading; the proof's limit point ψ_∞ works for every τ, and any ϕ ∈ G works when p(ψ) ≤ 3α/2
-- source:
--   Briët, Castro-Silva, Walter, Witteveen, arXiv:2610.06794v2, Theorem 3.4, p. 7

import Definitions.hex_9f.hex_da.Def_GaussConstCopies_TwoCopyTest

namespace GaussConstCopies

/-- **Theorem 3.4 (Robust property testing from spectral gap)** (arXiv:2610.06794v2,
Theorem 3.4, p. 7). Let `P` be an orthogonal projection on `H ⊗ H` (`H = ℓ²(ι)`, any Hilbert space)
that commutes with the swap, with `G = {ψ : p(ψ) = 1} ≠ ∅` (standing assumption, p. 5), and
`S = (P₁₂ + P₁₃ + P₂₃)/3`. Suppose `spec(S) ⊆ [0, α] ∪ {1}` for some `α ∈ [0, 2/3)` and set
`C_α = 1/(1 − 3α/2)`. Then for every pure state `ψ`:
(a) if `p(ψ) > 3α/2`, then `arccos F_G(ψ) ≤ ½ arcsin √(C_α (1 − p(ψ)))`;
(b) for all `τ ≥ 0`, `p(ψ) ≥ 1 − τ ⇒ F_G(ψ)² ≥ 1 − C_α τ`;
(c) there is `ϕ ∈ G` for which (a) and (b) hold with `|⟨ϕ|ψ⟩|` in place of `F_G(ψ)`. -/
theorem theorem_3_4 {ι : Type*} (P : Ell2 (ι × ι) →L[ℂ] Ell2 (ι × ι)) (hP : IsSwapSymProj P)
    (hG : (goodSet P).Nonempty) (L : ThreeCopyLift P) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 2 / 3)
    (hspec : spectrum ℂ (Sop L) ⊆ gapSet α) (ψ : Ell2 ι) (hψ : ‖ψ‖ = 1) :
    (3 / 2 * α < pAcc P ψ →
      Real.arccos (FG P ψ) ≤
        1 / 2 * Real.arcsin (Real.sqrt (1 / (1 - 3 / 2 * α) * (1 - pAcc P ψ)))) ∧
    (∀ τ : ℝ, 0 ≤ τ → 1 - τ ≤ pAcc P ψ → 1 - 1 / (1 - 3 / 2 * α) * τ ≤ FG P ψ ^ 2) ∧
    ∃ ϕ ∈ goodSet P,
      (3 / 2 * α < pAcc P ψ →
        Real.arccos ‖inner ℂ ϕ ψ‖ ≤
          1 / 2 * Real.arcsin (Real.sqrt (1 / (1 - 3 / 2 * α) * (1 - pAcc P ψ)))) ∧
      (∀ τ : ℝ, 0 ≤ τ → 1 - τ ≤ pAcc P ψ →
        1 - 1 / (1 - 3 / 2 * α) * τ ≤ ‖inner ℂ ϕ ψ‖ ^ 2) := by sorry

end GaussConstCopies
