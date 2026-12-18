-- Prove2me | Theorems.hex_d3.hex_f4.Thm_RightEntanglement_corollary_7
-- name    : RightEntanglement.corollary_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:22.276046+00:00
-- url     : https://prove2.me/theorems/d3f48178-c748-5255-9bbd-cdf915de05a3
-- title:
--   Corollary 7 — $\alpha^*(\Gamma_G)=q$ iff $G$ has a perfect strategy; $\alpha^*_{\mathrm{ME}}(\Gamma_G)=q$ iff a perfect maximally entangled one
-- statement:
--   Let $G$ be a game with nonempty finite question sets, nonempty finite answer sets and a full-support distribution, and $q=|X|+|Y|$. Then
--   $$\alpha^*(\Gamma_G)=q\iff G\text{ has a perfect finite-dimensional strategy},$$
--   $$\alpha^*_{\mathrm{ME}}(\Gamma_G)=q\iff G\text{ has a perfect finite-dimensional maximally entangled strategy}.$$
--
--   Differences from the source:
--   - encoding: finite-dimensional tensor-product strategies with a shared state → strategies `Strategy (Fin dA) (Fin dB)` with a pure shared unit vector ψ ∈ ℂ^{dA} ⊗ ℂ^{dB}; reason: a mixed state is purified with a finite ancilla on one side, which changes no correlation; same values and same perfect strategies
--   - encoding: maximally entangled strategies: a shared pure state whose Schmidt coefficients are all equal and nonzero → `IsMaxEntangled ψ`: the nonzero Schmidt coefficients of ψ are all equal (ρ_A² = Tr(ρ_A²) ρ_A); the local dimensions may exceed the Schmidt rank; reason: compressing a strategy to the Schmidt supports of its state gives a strategy of full Schmidt rank with the same correlations, so the values and the existence of perfect strategies are the same
--   - reading: zero-error codes and α* ("the largest feasible M" in the operator characterization (8) of [CLMW10]) → codes are the operator conditions (8) (`IsCode`); α* and α*_ME are the suprema over ℕ of the feasible M, with ρ = I_n/n for α*_ME; reason: the paper defines α* through (8) (p. 8) and does not prove the [CLMW10] equivalence; the feasible sets are nonempty and bounded, so the suprema are maxima
-- source:
--   L. Mančinska, The right entanglement for perfect nonlocality and zero-error communication, arXiv:2610.06512v1, Corollary 7, p. 15

import Definitions.hex_cd.hex_74.Def_RightEntanglement_ZeroError

namespace RightEntanglement

/-- Corollary 7 (optimal transmission and perfect play), arXiv:2610.06512v1, p. 15. For every game
`G` (nonempty finite question sets, nonempty answer sets, full-support distribution) and
`q = |X| + |Y|`: `α*(Γ_G) = q` iff `G` has a perfect finite-dimensional strategy, and
`α*_ME(Γ_G) = q` iff `G` has a perfect finite-dimensional maximally entangled strategy. -/
theorem corollary_7 {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (G : Game X Y A B) (hG : G.Valid) :
    (alphaStar (gameGraph G) = Fintype.card X + Fintype.card Y ↔
        ∃ (dA dB : ℕ) (S : Strategy (Fin dA) (Fin dB) X Y A B), winProb G S = 1) ∧
      (alphaStarME (gameGraph G) = Fintype.card X + Fintype.card Y ↔
        ∃ (dA dB : ℕ) (S : Strategy (Fin dA) (Fin dB) X Y A B),
          IsMaxEntangled S.ψ ∧ winProb G S = 1) := by sorry

end RightEntanglement
