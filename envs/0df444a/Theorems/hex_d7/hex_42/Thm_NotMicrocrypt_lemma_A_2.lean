-- Prove2me | Theorems.hex_d7.hex_42.Thm_NotMicrocrypt_lemma_A_2
-- name    : NotMicrocrypt.lemma_A_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:24.564814+00:00
-- url     : https://prove2.me/theorems/d742df74-fab0-59e9-bc6e-95aa94aba790
-- title:
--   Lemma A.2 (Posterior fitting)
-- statement:
--   Let $K\sim\pi$ take values in a set of at most $M$ keys, and let $(Y\mid K=k)\sim Q_k^{\otimes s}$. Suppose $K'=\mathrm{Post}(Y)$ has posterior-sampling error at most $\tau$ for $(K,Y)$ and always outputs a valid key. Then for every $0<\gamma<2$,
--   $$\Pr[H^2(Q_K,Q_{K'})>\gamma]\le\tfrac M2e^{-s\gamma/2}+\tau,\qquad(58)$$
--   $$\mathrm{TV}(L(K'),\pi)\le\tau.\qquad(59)$$
--
--   Differences from the source:
--   - reading: distributions Q_k (no domain stated) → distributions Q_k on a finite set, s ≥ 1; reason: Definition A.1 concerns a finite joint distribution, and the posterior-fitting procedure takes s ≥ 1 (p. 52)
--   - encoding: a randomized procedure Post that always outputs a valid key → a Markov kernel Post from transcripts to keys; reason: Lean convention; same procedures
-- source:
--   Gulati, Khurana, Tomer, How Not to Build Microcrypt, arXiv:2609.30253v1, Lemma A.2, p. 52

import Mathlib
import Definitions.hex_fb.hex_ca.Def_NotMicrocrypt_Posterior

open scoped BigOperators Matrix ComplexOrder

namespace NotMicrocrypt

/-- **Lemma A.2 (Posterior fitting)**, arXiv:2609.30253v1, p. 52. Let `K ∼ π` take values in a set of at
most `M` keys, and let `(Y | K = k) ∼ Q_k^{⊗s}` (`Q_k` distributions on a finite set, `s ≥ 1`).
Suppose `K′ = Post(Y)` has posterior-sampling error at most `τ` for `(K, Y)` (Definition A.1) and
always outputs a valid key. Then for every `0 < γ < 2`,
`Pr[H²(Q_K, Q_{K′}) > γ] ≤ (M/2) e^{−sγ/2} + τ` (58) and `TV(L(K′), π) ≤ τ` (59). -/
theorem lemma_A_2 {κ Ω : Type} [Fintype κ] [Fintype Ω] (M : ℕ) (hM : Fintype.card κ ≤ M)
    (π : κ → ℝ) (hπ : IsDist π) (Q : κ → Ω → ℝ) (hQ : ∀ k, IsDist (Q k)) (s : ℕ) (hs : 1 ≤ s)
    (Post : (Fin s → Ω) → κ → ℝ) (hPost : IsKernel Post) (τ : ℝ)
    (hτ : PostErrLE (fun p : κ × (Fin s → Ω) => π p.1 * prodDist (Q p.1) s p.2) Post τ) :
    (∀ γ : ℝ, 0 < γ → γ < 2 →
      ∑ k, ∑ y : Fin s → Ω, ∑ k', π k * prodDist (Q k) s y * Post y k' *
          (if hell (Q k) (Q k') ^ 2 > γ then 1 else 0)
        ≤ (M / 2 : ℝ) * Real.exp (-(s * γ / 2)) + τ) ∧
    tv (fun k' => ∑ k, ∑ y : Fin s → Ω, π k * prodDist (Q k) s y * Post y k') π ≤ τ := by sorry

end NotMicrocrypt
