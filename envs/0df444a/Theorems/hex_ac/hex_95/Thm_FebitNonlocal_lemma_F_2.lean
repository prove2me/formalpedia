-- Prove2me | Theorems.hex_ac.hex_95.Thm_FebitNonlocal_lemma_F_2
-- name    : FebitNonlocal.lemma_F_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:11:26.698403+00:00
-- url     : https://prove2.me/theorems/ac95a477-8c66-5277-8eb8-d4f3cb3d8775
-- title:
--   Lemma F.2 — maximal violation of Bell inequality II ⇒ $-\mathcal X_1\cdots\mathcal X_N$ stabilizes the conditional state, $\mathcal X_i^2=\mathcal Z_i^2=1$, $\{\mathcal X_i,\mathcal Z_i\}=0$ on it
-- statement:
--   Let $N\ge2$, let $|\hat\psi\rangle$ be a unit vector of a complex Hilbert space (the conditional state) and let $M^{(i)}_x$ ($i=1,\dots,N$, $x\in\{0,1\}$) be binary observables (self-adjoint with square $1$), observables of different parties commuting. Define $\mathcal X_i,\mathcal Z_i$ by (F.14). If Bell inequality II, Eq. (F.11), is maximally violated, $\langle\hat\psi|B_2|\hat\psi\rangle=\beta_Q=2(N-1)\sqrt2$, then $-\mathcal X_1\cdots\mathcal X_N|\hat\psi\rangle=|\hat\psi\rangle$ (F.17) and, for every $i$, $\mathcal X_i^2|\hat\psi\rangle=\mathcal Z_i^2|\hat\psi\rangle=|\hat\psi\rangle$ and $\{\mathcal X_i,\mathcal Z_i\}|\hat\psi\rangle=0$ (F.18).
--
--   Differences from the source:
--   - generalization: observables of the N parties acting on the tensor factors of the conditional state |ψ̂⟩_cond (F.13) → self-adjoint M with M² = 1 on one Hilbert space, observables of different parties commuting; reason: a tensor-product strategy is a commuting one (operators on different factors commute), so the paper's statement is the special case; the proof (sum of squares) only uses commutation
--   - reading: "Bell inequality II is maximally violated" → ⟨ψ̂, B ψ̂⟩ = β_Q = 2(N−1)√2; reason: β_Q is the quantum bound stated after (F.11)
--   - reading: "conditional observables" M̂_x = Π̂^{1+} − Π̂^{1−} on the conditional subspace → binary observables (self-adjoint, square 1) on the space of the conditional state; reason: the paper treats them as Hermitian unitary observables on the conditional subspace (Supplemental Material K.1, p. 54)
--   - encoding: N parties, the paper's Lemma for the N of Theorem B.2 (N ≥ 3) and of Theorem F.9 (N = 2) → every N ≥ 2, parties 1, …, N = indices 0, …, N−1; reason: the statement is used for N ≥ 3 and N = 2; N ≥ 2 covers both
-- source:
--   arXiv:2606.12363v1, Lemma F.2, pp. 34

import Mathlib
import Definitions.hex_7c.hex_a2.Def_FebitNonlocal_Basic
import Definitions.hex_3c.hex_0f.Def_FebitNonlocal_SelfTest

namespace FebitNonlocal

open scoped InnerProductSpace

/-- **Lemma F.2** (arXiv:2606.12363v1, pp. 33-34). Let `M^{(i)}_x` (`i = 1, …, N` = indices
`0, …, N-1`, `N ≥ 2`, `x ∈ {0, 1}`) be binary observables (self-adjoint, square `1`) on the
conditional space, operators of different parties commuting, and `ψ̂` the unit conditional state.
If Bell inequality II, Eq. (F.11), is maximally violated, `⟨ψ̂, B ψ̂⟩ = β_Q = 2(N−1)√2`, then
`−𝒳₁ ⋯ 𝒳_N |ψ̂⟩ = |ψ̂⟩ (F.17)` and, for every `i`, `𝒳ᵢ²|ψ̂⟩ = 𝒵ᵢ²|ψ̂⟩ = |ψ̂⟩`,
`{𝒳ᵢ, 𝒵ᵢ}|ψ̂⟩ = 0` (F.18), with `𝒳ᵢ, 𝒵ᵢ` of (F.14). -/
theorem lemma_F_2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (N : ℕ) (hN : 2 ≤ N) (M : Fin N → Fin 2 → E →L[ℂ] E)
    (hsa : ∀ i x, IsSelfAdjoint (M i x)) (hsq : ∀ i x, M i x * M i x = 1)
    (hcomm : ∀ i j, i ≠ j → ∀ x y, Commute (M i x) (M j y))
    (ψ : E) (hψ : ‖ψ‖ = 1)
    (hmax : ⟪ψ, bellII M ψ⟫_ℂ = 2 * ((N - 1 : ℕ) : ℂ) * (Real.sqrt 2 : ℂ)) :
    -Xprod M ψ = ψ ∧
      ∀ i : Fin N,
        Xobs (decide (i.val = 0)) (M i 0) (M i 1) (Xobs (decide (i.val = 0)) (M i 0) (M i 1) ψ) = ψ ∧
        Zobs (decide (i.val = 0)) (M i 0) (M i 1) (Zobs (decide (i.val = 0)) (M i 0) (M i 1) ψ) = ψ ∧
        Xobs (decide (i.val = 0)) (M i 0) (M i 1) (Zobs (decide (i.val = 0)) (M i 0) (M i 1) ψ) +
          Zobs (decide (i.val = 0)) (M i 0) (M i 1) (Xobs (decide (i.val = 0)) (M i 0) (M i 1) ψ)
          = 0 := by sorry

end FebitNonlocal
