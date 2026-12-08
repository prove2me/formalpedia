-- Prove2me | Theorems.hex_92.hex_75.Thm_QCTradeoff_lemma_3_1
-- name    : QCTradeoff.lemma_3_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:24:43.337203+00:00
-- url     : https://prove2.me/theorems/92756e39-969f-55bd-a0ee-82a8c4f224a8
-- title:
--   Lemma 3.1 — $M_\epsilon(E,R)$ is nonincreasing in $R$ and jointly convex in $(\epsilon,R)$
-- statement:
--   Let $E$ be a valid ensemble on any finite label set (for instance a block ensemble $E^{\otimes n}$). Then:
--   1. for every $\epsilon$ and $0\le R_1\le R_2$, $M_\epsilon(E,R_2)\le M_\epsilon(E,R_1)$;
--   2. for finitely many $\epsilon_k>0$, $R_k\ge0$ and probabilities $\lambda_k$ ($\lambda_k\ge0$, $\sum_k\lambda_k=1$),
--   $$M_\epsilon(E,R)\le\sum_k\lambda_kM_{\epsilon_k}(E,R_k),\qquad \epsilon=\sum_k\lambda_k\epsilon_k,\ R=\sum_k\lambda_kR_k\quad(\text{Eq. }(25)).$$
--
--   Differences from the source:
--   - encoding: "monotonically decreasing function of R" → antitone on R ≥ 0 (0 ≤ R₁ ≤ R₂); reason: rates are nonnegative; for R < 0 the set T_ε(E, R) is empty and the real infimum is the junk value 0
--   - encoding: "any set of ε_k > 0 and R_k ≥ 0 as well as probabilities" → a finite family indexed by Fin m; reason: the convex combination in (25) is finite
--   - encoding: squared fidelity F(ρ, ω) of Eq. (6) → ⟨ϕ|ρ|ϕ⟩ against the pure state |ϕ⟩ (Eq. (7)); reason: every fidelity in the statement has a pure second argument, where (6) and (7) agree
--   - encoding: S(A : C), S(A : B|C) of the state (17) (Eqs. (18)-(19)) → H(l : j) and Σ_j q_j χ(E_j) (the expressions of p. 10 and Eq. (21)); reason: the paper's own identities for the cq state (17); same values
--   - encoding: visible encoder "an arbitrary association of input states to output states" (p. 7) of the form (9), CPTP decoder → cq encoding I ↦ Σ_j p(j|I) ω_{I,j} ⊗ |j⟩⟨j| on registers Fin d_B, Fin d_C of any size; decoder a Kraus-form channel; reason: Eq. (9) is the most general encoder output with a classical register; every CPTP map has a finite Kraus form
-- source:
--   P. Hayden, R. Jozsa, A. Winter, Trading quantum for classical resources in quantum data compression, arXiv:quant-ph/0204038v1, Lemma 3.1, p. 11

import Mathlib
import Definitions.hex_9f.hex_50.Def_QCTradeoff_VisibleCode

set_option autoImplicit false

open Matrix

namespace QCTradeoff

/-- **Lemma 3.1** (arXiv:quant-ph/0204038v1, p. 11). For a valid ensemble `E` (any finite label set,
for instance a block ensemble `E^{⊗n}`), `M_ε(E, R)` is nonincreasing in `R ≥ 0` and jointly convex
in `(ε, R)`: for finitely many `ε_k > 0`, `R_k ≥ 0` and probabilities `λ_k`,
`M_ε(E, R) ≤ ∑_k λ_k M_{ε_k}(E, R_k)` with `ε = ∑_k λ_k ε_k` and `R = ∑_k λ_k R_k` (Eq. (25)). -/
theorem lemma_3_1 {L K : Type} [Fintype L] [Fintype K] [DecidableEq K] (E : Ensemble L K)
    (hE : E.IsValid) :
    (∀ ε R₁ R₂ : ℝ, 0 ≤ R₁ → R₁ ≤ R₂ → Meps E ε R₂ ≤ Meps E ε R₁) ∧
    (∀ (m : ℕ) (lam ε R : Fin m → ℝ), (∀ k, 0 ≤ lam k) → ∑ k, lam k = 1 →
      (∀ k, 0 < ε k) → (∀ k, 0 ≤ R k) →
      Meps E (∑ k, lam k * ε k) (∑ k, lam k * R k) ≤ ∑ k, lam k * Meps E (ε k) (R k)) := by sorry

end QCTradeoff
