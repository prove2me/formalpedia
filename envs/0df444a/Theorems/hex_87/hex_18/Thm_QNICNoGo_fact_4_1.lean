-- Prove2me | Theorems.hex_87.hex_18.Thm_QNICNoGo_fact_4_1
-- name    : QNICNoGo.fact_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:43:55.68276+00:00
-- url     : https://prove2.me/theorems/87189b4c-3b10-5091-9ed2-27539bcb6e21
-- title:
--   Fact 4.1: the Bell-projection supermap is a retraction onto $\{1_A\otimes B\}$
-- statement:
--   Let $\Theta$ be the Bell-projection supermap on maps $L(A\otimes B)\to L(A\otimes C)$,
--   $$\Theta(N)(\rho)=\mathrm{Tr}_{ZA'}\big[(\Phi^+_{ZA'}\otimes1_{AC})(N_{A'B\to A'C}\otimes1_{ZA})(\Phi^+_{ZA'}\otimes\rho_{AB})\big].$$
--   Then $\Theta$ is a retraction onto $\mathcal M=\{1_A\otimes B: B\in L(B,C)\}$: $\Theta(N)\in\mathcal M$ for every map $N$, and $\Theta(1_A\otimes B)=1_A\otimes B$. Moreover $\Theta$ is physically realizable.
--
--   The supermap is implicit in the QCA simulator: it turns the real attack map into one acting trivially on the message.
--
--   Differences from the source:
--   - reading: printed type "Θ : L(AB) → L(AC)" and "B ∈ L(B, C)" → a supermap on maps L(A ⊗ B) → L(A ⊗ C), and B a map L(B) → L(C); reason: notation used throughout §4
--   - generalization: Θ is a retraction onto M (Θ(N) ∈ M for completely positive N, Definition 4.1) → additionally Θ(N) ∈ M for every map N, and Θ is physically realizable; reason: the paper's proof shows Θ(N) ∈ M for any N; physical realizability (append Φ⁺, post-select Φ⁺) is the standing convention used by Lemmas 4.3, 4.5. The stated conclusion contains the printed one
-- source:
--   Spooner, Tromanhauser, On Removing Interaction from Quantum Proofs, arXiv:2609.38387v1, Fact 4.1, p. 14

import Definitions.hex_99.hex_19.Def_QNICNoGo_Supermap

set_option autoImplicit false

open scoped Matrix ComplexOrder

namespace QNICNoGo

/-- **Fact 4.1** (p. 14). The Bell-projection supermap `Θ` is a retraction onto
`M = {1_A ⊗ B : B ∈ L(B, C)}`: `Θ(N) ∈ M` for every map `N` (in particular every completely
positive one) and `Θ` fixes every element of `M`. It is physically realizable. -/
theorem fact_4_1 {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] :
    IsRetraction (bellProj a b c) (idTensorSet a b c) ∧
      (∀ N : LMap (a × b) (a × c), bellProj a b c N ∈ idTensorSet a b c) ∧
      PhysReal (bellProj a b c) := by sorry

end QNICNoGo
