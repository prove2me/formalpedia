-- Prove2me | Theorems.hex_bf.hex_96.Thm_SelfTestG5_corollary_2_5
-- name    : SelfTestG5.corollary_2_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T03:36:33.226391+00:00
-- url     : https://prove2.me/theorems/bf9634bd-6036-5935-85fe-2fb772d19b78
-- title:
--   Corollary 2.5 (Pseudo-telepathy and the necessity of nonmaximal entanglement) — classical value $11/12$, quantum value $1$, no maximally entangled state wins perfectly
-- statement:
--   The game $G_5$ has classical value $11/12$ and quantum value one. No maximally entangled state of any finite dimension admits a perfect strategy for $G_5$: if the shared state is $|\psi\rangle\langle\psi|$ with $\psi$ maximally entangled (all nonzero Schmidt coefficients equal, any Schmidt rank), then $\omega(G_5;|\psi\rangle\langle\psi|,M,N)\neq1$ for all POVMs $M$, $N$.
--
--   Differences from the source:
--   - encoding: classical value (best classical strategy, shared randomness allowed) → supremum over finite shared-randomness mixtures of deterministic answer functions; reason: every classical strategy's winning probability is such a mixture; local randomness is a special case
--   - encoding: quantum value (supremum over finite-dimensional strategies) → the published `entangledValue G5`; reason: same supremum over mixed-state POVM strategies of any finite dimension
--   - encoding: maximally entangled state: nonzero Schmidt coefficients all equal → $\psi=r^{-1/2}\sum_{k<r}\alpha_k\otimes\beta_k$, $r\ge1$, orthonormal $(\alpha_k)$, $(\beta_k)$; 'admits a perfect strategy' = some strategy with state $|\psi\rangle\langle\psi|$ has $\omega=1$; reason: this is the Schmidt form with $r$ equal coefficients $r^{-1/2}$
-- source:
--   R. Chen, Robust self-testing of nonmaximal entanglement from a reduced inner product game, arXiv:2609.24349v1, Corollary 2.5, p. 4

import Mathlib
import Definitions.hex_ad.hex_47.Def_SelfTestG5_Game
import Definitions.hex_f1.hex_47.Def_SelfTestG5_Values

open Matrix
open scoped Kronecker

namespace SelfTestG5

/-- **Corollary 2.5 (Pseudo-telepathy and the necessity of nonmaximal entanglement)**
(arXiv:2609.24349v1, p. 4). The game `G5` has classical value `11/12` and quantum value one, and no
maximally entangled pure state of any finite dimension (any Schmidt rank) admits a perfect strategy:
for every strategy whose state is `|ψ⟩⟨ψ|` with `ψ` maximally entangled, `ω(G5; ρ, M, N) ≠ 1`. -/
theorem corollary_2_5 :
    classicalValue G5 = 11 / 12 ∧ SelfTestG5.QPR.entangledValue G5 = 1 ∧
      ∀ (S : SelfTestG5.QPR.Strategy G5) (ψ : S.Alice × S.Bob → ℂ),
        IsMaximallyEntangled ψ → S.state.matrix = Matrix.vecMulVec ψ (star ψ) →
        S.winProbability ≠ 1 := by sorry

end SelfTestG5
