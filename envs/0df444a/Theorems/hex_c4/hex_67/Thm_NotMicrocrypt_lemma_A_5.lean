-- Prove2me | Theorems.hex_c4.hex_67.Thm_NotMicrocrypt_lemma_A_5
-- name    : NotMicrocrypt.lemma_A_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:27.057423+00:00
-- url     : https://prove2.me/theorems/c4672c43-5fbc-5b4c-9952-51005dd54eae
-- title:
--   Lemma A.5 (Verification with average correctness)
-- statement:
--   Let $\rho_k=|\psi_k\rangle\langle\psi_k|$, and let $E_{k'}$, with $0\le E_{k'}\le I$, be the verifier's single-copy acceptance effect for candidate key $k'$. Suppose $\mathbb E_{K\sim\pi}\mathrm{Tr}(E_K\rho_K)\ge1-\nu(n)$ (71). Suppose a learning algorithm returns $K'$, with the joint law of $(K,K')$ having $K\sim\pi$, with fidelity-failure probability at most $\delta$ at error $\varepsilon$ and $\mathrm{TV}(L(K'),\pi)\le\delta$. Then its acceptance probability on a fresh challenge copy is at least $1-\nu(n)-2\delta-\sqrt\varepsilon$ (72).
--
--   Differences from the source:
--   - generalization: states on X = {0,1}^n → states on any finite set X; reason: specializes at X = {0,1}^n; the argument uses only finiteness
--   - encoding: the learning algorithm and its output K′ → any joint law J of (K, K′) with first marginal π; reason: the lemma uses only the joint law of (K, K′) and a fresh copy of |ψ_K⟩
-- source:
--   Gulati, Khurana, Tomer, How Not to Build Microcrypt, arXiv:2609.30253v1, Lemma A.5, p. 56

import Mathlib
import Definitions.hex_fb.hex_ca.Def_NotMicrocrypt_Posterior

open scoped BigOperators Matrix ComplexOrder

namespace NotMicrocrypt

/-- **Lemma A.5 (Verification with average correctness)**, arXiv:2609.30253v1, p. 56. Let
`ρ_k = |ψ_k⟩⟨ψ_k|` (normalized states on a finite set), and let `E_{k′}` (`0 ≤ E_{k′} ≤ I`) be the
verifier's single-copy acceptance effect for candidate key `k′`. Suppose
`E_{K∼π} Tr(E_K ρ_K) ≥ 1 − ν(n)` (71). If a learning algorithm returns `K′` (joint law `J` of
`(K, K′)` with `K ∼ π`) with fidelity-failure probability at most `δ` at error `ε` and
`TV(L(K′), π) ≤ δ`, then its acceptance probability on a fresh challenge copy,
`E_{(K,K′)∼J} Tr(E_{K′} ρ_K)`, is at least `1 − ν(n) − 2δ − √ε` (72). -/
theorem lemma_A_5 {κ X : Type} [Fintype κ] [Fintype X] [DecidableEq X]
    (π : κ → ℝ) (hπ : IsDist π) (ψ : κ → X → ℂ) (hψ : ∀ k, IsUnitVec (ψ k))
    (E : κ → Matrix X X ℂ) (hE : ∀ k, IsEffect (E k)) (ν : ℝ)
    (h71 : ∑ k, π k * (E k * proj (ψ k)).trace.re ≥ 1 - ν)
    (J : κ × κ → ℝ) (hJ : IsDist J) (hJK : ∀ k, ∑ k', J (k, k') = π k) (ε δ : ℝ)
    (hfail : ∑ k, ∑ k', J (k, k') * (if ‖inner (ψ k') (ψ k)‖ ^ 2 < 1 - ε then 1 else 0) ≤ δ)
    (htv : tv (fun k' => ∑ k, J (k, k')) π ≤ δ) :
    ∑ k, ∑ k', J (k, k') * (E k' * proj (ψ k)).trace.re ≥ 1 - ν - 2 * δ - Real.sqrt ε := by sorry

end NotMicrocrypt
