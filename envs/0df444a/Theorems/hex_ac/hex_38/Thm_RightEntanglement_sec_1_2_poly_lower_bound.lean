-- Prove2me | Theorems.hex_ac.hex_38.Thm_RightEntanglement_sec_1_2_poly_lower_bound
-- name    : RightEntanglement.sec_1_2_poly_lower_bound
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:20.716485+00:00
-- url     : https://prove2.me/theorems/ac3896a5-da24-594e-b4f1-076ecf53cb20
-- title:
--   Section 1.2 (unnumbered) — $\omega_{\mathrm{ME}}(G^{\otimes n})\ge\binom{n+d-1}{d-1}^{-1}$ for a game with a perfect strategy of Schmidt rank $d$
-- statement:
--   Let $G$ be a game (nonempty finite question and answer sets, full-support distribution) admitting a perfect finite-dimensional strategy whose shared pure state $|\psi\rangle$ has Schmidt rank $d$. Then for every $n\ge0$ the $n$-fold parallel repetition satisfies
--   $$\omega_{\mathrm{ME}}(G^{\otimes n})\ge\binom{n+d-1}{d-1}^{-1},$$
--   so $\omega_{\mathrm{ME}}(G^{\otimes n})$ cannot decay exponentially in $n$.
--
--   Differences from the source:
--   - encoding: finite-dimensional tensor-product strategies with a shared state → strategies `Strategy (Fin dA) (Fin dB)` with a pure shared unit vector ψ ∈ ℂ^{dA} ⊗ ℂ^{dB}; reason: a mixed state is purified with a finite ancilla on one side, which changes no correlation; same values and same perfect strategies
--   - encoding: maximally entangled strategies: a shared pure state whose Schmidt coefficients are all equal and nonzero → `IsMaxEntangled ψ`: the nonzero Schmidt coefficients of ψ are all equal (ρ_A² = Tr(ρ_A²) ρ_A); the local dimensions may exceed the Schmidt rank; reason: compressing a strategy to the Schmidt supports of its state gives a strategy of full Schmidt rank with the same correlations, so the values and the existence of perfect strategies are the same
--   - encoding: G^{⊗n} (not defined in the paper) → the standard parallel repetition: questions Xⁿ, Yⁿ, answers Aⁿ, Bⁿ, product distribution, win iff every coordinate wins; reason: the standard definition
--   - encoding: Schmidt rank d of |ψ⟩ → the rank of the coefficient matrix of ψ; reason: the number of nonzero Schmidt coefficients
-- source:
--   L. Mančinska, The right entanglement for perfect nonlocality and zero-error communication, arXiv:2610.06512v1, Section 1.2, polynomial lower bound on ω_ME(G^⊗n) (unnumbered, PDF 6), p. 6

import Definitions.hex_b3.hex_c2.Def_RightEntanglement_Games

namespace RightEntanglement

/-- Section 1.2, arXiv:2610.06512v1, p. 6 (unnumbered): for a game `G` admitting a perfect
finite-dimensional strategy whose shared state `|ψ⟩` has Schmidt rank `d`, the maximally entangled
value of the `n`-fold parallel repetition satisfies
`ω_ME(G^{⊗n}) ≥ binom(n + d − 1, d − 1)^{-1}` for every `n` (so it cannot decay exponentially in `n`). -/
theorem sec_1_2_poly_lower_bound {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (G : Game X Y A B) (hG : G.Valid) (dA dB : ℕ)
    (S : Strategy (Fin dA) (Fin dB) X Y A B) (hS : winProb G S = 1) (n : ℕ) :
    1 / ((Nat.choose (n + schmidtRank S.ψ - 1) (schmidtRank S.ψ - 1) : ℕ) : ℝ) ≤
      meValue (parRep G n) := by sorry

end RightEntanglement
