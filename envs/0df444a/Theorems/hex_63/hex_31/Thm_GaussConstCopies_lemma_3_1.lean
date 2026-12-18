-- Prove2me | Theorems.hex_63.hex_31.Thm_GaussConstCopies_lemma_3_1
-- name    : GaussConstCopies.lemma_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:56:13.334487+00:00
-- url     : https://prove2.me/theorems/63314795-bfb3-5757-9fb5-ccc904312076
-- title:
--   Lemma 3.1 — the gradient flow of $p$ has a unique smooth global solution from every pure state
-- statement:
--   Let $H$ be any Hilbert space and $P$ an orthogonal projection on $H\otimes H$ commuting with the swap. Let $\operatorname{grad}p(\psi)=4(I\otimes\langle\psi|)P|\psi\rangle^{\otimes2}-4p(\psi)|\psi\rangle$ (Eq. (3.4)). For every unit vector $\psi_0$ there is a curve $(\psi_t)_{t\ge0}$ in $H$ such that:
--
--   - $\psi_0$ is the initial state, and $t\mapsto\psi_t$ is $C^\infty$ on $[0,\infty)$;
--   - $\dot\psi_t=\operatorname{grad}p(\psi_t)$ for all $t\ge0$, one-sided at $t=0$;
--   - $\|\psi_t\|=1$ for all $t$;
--   - every curve with the same initial vector that solves the same equation on $[0,\infty)$ coincides with $(\psi_t)$ there.
--
--   Thus the gradient flow (3.3) has a smooth unique global solution.
--
--   Differences from the source:
--   - encoding: H an arbitrary (possibly infinite-dimensional) Hilbert space → ℓ²(ι) for an arbitrary index type ι, with H⊗H = ℓ²(ι×ι) and H^{⊗3} = ℓ²(ι×ι×ι); reason: every Hilbert space is unitarily equivalent to ℓ² of an orthonormal basis, and ℓ²(α)⊗ℓ²(β) = ℓ²(α×β)
--   - encoding: P commutes with the swap operator → P (swapVec Φ) = swapVec (P Φ) for every Φ; reason: the same identity, with the swap written as the relabelling (i, j) ↦ (j, i)
--   - reading: the gradient flow ψ̇_t = grad p(ψ_t) on the projective space P(H) → the ODE γ'(t) = gradField P (γ t) for unit-vector representatives in H (derivative within [0, ∞)), with ‖γ t‖ = 1; reason: the paper identifies T_ψP(H) with |ψ⟩^⊥ and allows Eq. (3.4) as the definition of the vector field (p. 5); grad p(ψ) ⊥ ψ and grad p(e^{iθ}ψ) = e^{iθ} grad p(ψ), so this lift projects to the flow on P(H)
--   - reading: smooth unique global solution → C^∞ on [0, ∞) (ContDiffOn ℝ ⊤), defined for all t ≥ 0, unique among all solutions on [0, ∞) with the same initial vector; reason: the literal meaning, as used in the proof of Theorem 3.4
--   - generalization: standing assumption G ≠ ∅ of Section 3 (p. 5) → no assumption on G; reason: the statement does not involve G and its proof does not use it; with G ≠ ∅ added it is the source statement
-- source:
--   Briët, Castro-Silva, Walter, Witteveen, arXiv:2610.06794v2, Lemma 3.1, p. 5

import Definitions.hex_9f.hex_da.Def_GaussConstCopies_TwoCopyTest

namespace GaussConstCopies

/-- **Lemma 3.1** (arXiv:2610.06794v2, Lemma 3.1, p. 5). Let `P` be an orthogonal projection on
`H ⊗ H` (`H = ℓ²(ι)`, any Hilbert space) commuting with the swap. For every initial pure state
`ψ₀`, the gradient flow `ψ̇_t = grad p(ψ_t)` of Eq. (3.3), with `grad p` given by Eq. (3.4)
(`gradField`), has a unique global solution `(ψ_t)_{t ≥ 0}`, and it is smooth.

The flow on `P(H)` is written for unit-vector representatives (horizontal lift): `γ(0) = ψ₀`,
`γ` is `C^∞` on `[0, ∞)`, `γ'(t) = grad p(γ(t))` for all `t ≥ 0` (one-sided at `t = 0`), `γ(t)` stays a
unit vector, and every curve with the same initial vector solving the same equation on
`[0, ∞)` coincides with `γ` there. -/
theorem lemma_3_1 {ι : Type*} (P : Ell2 (ι × ι) →L[ℂ] Ell2 (ι × ι)) (hP : IsSwapSymProj P)
    (ψ₀ : Ell2 ι) (hψ₀ : ‖ψ₀‖ = 1) :
    ∃ γ : ℝ → Ell2 ι, γ 0 = ψ₀ ∧ ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ (Set.Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt γ (gradField P (γ t)) (Set.Ici 0) t) ∧
      (∀ t : ℝ, 0 ≤ t → ‖γ t‖ = 1) ∧
      ∀ γ' : ℝ → Ell2 ι, γ' 0 = ψ₀ →
        (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt γ' (gradField P (γ' t)) (Set.Ici 0) t) →
        ∀ t : ℝ, 0 ≤ t → γ' t = γ t := by sorry

end GaussConstCopies
