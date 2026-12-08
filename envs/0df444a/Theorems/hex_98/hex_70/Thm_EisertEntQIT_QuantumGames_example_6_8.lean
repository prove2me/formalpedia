-- Prove2me | Theorems.hex_98.hex_70.Thm_EisertEntQIT_QuantumGames_example_6_8
-- name    : EisertEntQIT.QuantumGames.example_6_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:09:37.207608+00:00
-- url     : https://prove2.me/theorems/98706065-b594-5fa4-8d77-eca18de08b7f
-- title:
--   Example 6.8 — Chicken with $S^{(6.3)}$: several mixed equilibria, closed under duality (6.47); $(R,R)$ pays 4 (corrected: $(R,R)$ not the only self-dual equilibrium)
-- statement:
--   Quantum Chicken game (pay-offs of Fig. 6.8) with initial state $\psi_{CC}$, both players allowed mixed strategies over all local unitaries $S^{(6.3)}$.
--
--   1. More than one Nash equilibrium is present: there are two mixed Nash equilibria with different expected pay-offs for Alice.
--   2. Equilibria emerge in pairs as in Example 6.3: for every mixed Nash equilibrium $\big((p_i,U_i),(q_j,V_j)\big)$, the dual pair $\big((p_i,QU_iQ^\dagger),(q_j,QV_jQ^\dagger)\big)$ of (6.47) is a mixed Nash equilibrium with the same expected pay-offs for both players.
--   3. Alice and Bob each have mixed strategies realizing $R:\rho\mapsto\mathbb 1/4$, and every such pair $(R,R)$ is a Nash equilibrium in mixed strategies with $P_A(R,R)=P_B(R,R)=4$, which equals the expected pay-off $\sum_{x,y}A_{xy}\cdot\frac14=\sum_{x,y}B_{xy}\cdot\frac14=4$ of the classical game when both players choose $C$ and $D$ with probability $1/2$.
--   4. The mixed strategies (6.40)-(6.41), each pure strategy with probability $1/2$, form a Nash equilibrium of the quantum Chicken game with $P_A=P_B=5$, and its dual pair (6.47) is equivalent in the sense of (6.4) to it for both players; so $(R,R)$ is not the single equilibrium equivalent to its dual.
--
--   Differences from the source:
--   - encoding: a quantum strategy E ≃ U, measurement projectors π_xy built from the vectors (6.12)-(6.15) → the strategy is its 2×2 matrix U; π_xy = |ψ_xy⟩⟨ψ_xy| with ψ_xy = (X_x ⊗ X_y)ψ_CC, X_C = C, X_D = D; reason: the pay-offs depend only on (U ⊗ V)ρ(U ⊗ V)†, and (X_x ⊗ X_y)ψ_CC equals (6.12)-(6.15) up to a sign, so the projectors are the source's
--   - reading: Chicken pay-offs A_CD = B_DC = 8, A_DC = B_CD = 2 as printed in Eqs. (6.63)-(6.64) → A_CD = B_DC = 2, A_DC = B_CD = 8 (the matrix of Fig. 6.8); reason: Fig. 6.8, the text below it (pure equilibria (C,D), (D,C), mixed pay-off 4) and Example 6.7 (P_B(D,Q) = 8, P_B(D,C) = 2) all require the figure; with the printed values C would be dominant and (C,C) the unique classical equilibrium
--   - encoding: mixed quantum strategies (6.38)-(6.39): unitaries U⁽ⁱ⁾ chosen with probabilities p⁽ⁱ⁾; equilibrium in mixed strategies → MixedStrategy S63: a finitely supported probability weight on S63; the pay-off is evaluated on the final state (6.38); a mixed Nash equilibrium is the published IsPureNash of the game whose strategies are the mixed strategies; reason: a weight function is a finite list of pure strategies with probabilities (repeated entries merged); no instance changes
--   - reading: "more than one Nash equilibrium is present" → there exist two mixed Nash equilibria over S(6.3) whose expected pay-offs for Alice differ; reason: different pay-offs make the two equilibria distinct
--   - reading: "all Nash equilibria emerge at least in pairs as above" → for every mixed Nash equilibrium the dual pair (conjugation of every pure strategy by Q, Eq. (6.47)) is a mixed Nash equilibrium with the same expected pay-offs; reason: "as above" refers to the dual equilibrium of Example 6.3, p. 114; the dual can coincide with the original (as for (R, R)), so distinctness is not claimed
--   - reading: R is "the simple map ρ ↦ σ = 1/4" (6.48), realized by Alice as in (6.49) → any mixed strategy of Alice with Σ p_i (U_i ⊗ 1)ρ(U_i ⊗ 1)† = 1/4 and any of Bob with Σ q_j (1 ⊗ V_j)ρ(1 ⊗ V_j)† = 1/4; existence of both, and every such pair is a mixed Nash equilibrium with the stated pay-off; reason: the source identifies R with its action on the initial state; the clause holds for every realization
--   - correction: "The focal equilibrium is given by (R, R) ... which is the same as the mixed strategy of the classical game", focality being, by p. 115, the property of being the one equilibrium equivalent to its dual → (R, R) is a mixed Nash equilibrium with pay-off 4, the classical (1/2, 1/2) mixture pays 4, and the equilibrium (6.40)-(6.41) with probabilities 1/2 (pay-off 5) is also equivalent to its dual; reason: counterexample: the dual pair of (6.40)-(6.41) induces the same channels as the original (Q·1·Q† = 1, Q(−Q)Q† = −Q, QDQ† = −D, Q E_B⁽²⁾ Q† = −E_B⁽²⁾), so the selection of (R, R) as the unique self-dual equilibrium fails (DISPROOF.md §3)
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Example 6.8, p. 118

import Mathlib
import Definitions.hex_ef.hex_de.Def_EisertEntQIT_QuantumGames_TwoQubitGame

open scoped Matrix

namespace EisertEntQIT.QuantumGames

/-- **Example 6.8** (corrected: `(R, R)` is not the only equilibrium equivalent to its dual) (Eisert,
arXiv:quant-ph/0610253v1, p. 118). In the quantum Chicken game
(pay-offs of Fig. 6.8) with initial state `ψ_CC` and both players allowed mixed strategies over all
local unitaries `S^(6.3)`:
* more than one Nash equilibrium is present (two mixed equilibria with different pay-offs);
* Nash equilibria emerge in pairs as in Example 6.3: with every equilibrium `(U_A⁽ⁱ⁾, p_A⁽ⁱ⁾)`,
  `(U_B⁽ʲ⁾, p_B⁽ʲ⁾)` the dual pair `(Q U_A⁽ⁱ⁾ Q†, p_A⁽ⁱ⁾)`, `(Q U_B⁽ʲ⁾ Q†, p_B⁽ʲ⁾)` of Eq. (6.47) is a
  Nash equilibrium with the same expected pay-offs;
* the focal equilibrium `(R, R)`, `R : ρ ↦ 1/4`, exists and pays `P_A(R, R) = P_B(R, R) = 4`, which
  is the pay-off of the classical mixed strategy choosing `C` and `D` with probability `1/2` each;
* (correction of the focal-point claim, cf. Example 6.3) the mixed strategies (6.40)-(6.41), each
  pure strategy with probability `1/2`, form a Nash equilibrium with pay-off `5` to both players
  whose dual pair (6.47) is equivalent (6.4) to it for both players, so `(R, R)` is not the single
  equilibrium equivalent to its dual. -/
theorem example_6_8 :
    (∃ μA μB μA' μB' : MixedStrategy S63,
      CompetingChains.Cournot.IsPureNash (mixedPayoff psiCC chickenTableA (SA := S63) (SB := S63))
        (mixedPayoff psiCC chickenTableB (SA := S63) (SB := S63)) μA μB ∧
      CompetingChains.Cournot.IsPureNash (mixedPayoff psiCC chickenTableA (SA := S63) (SB := S63))
        (mixedPayoff psiCC chickenTableB (SA := S63) (SB := S63)) μA' μB' ∧
      mixedPayoff psiCC chickenTableA μA μB ≠ mixedPayoff psiCC chickenTableA μA' μB') ∧
    (∀ μA μB : MixedStrategy S63,
      CompetingChains.Cournot.IsPureNash (mixedPayoff psiCC chickenTableA (SA := S63) (SB := S63))
        (mixedPayoff psiCC chickenTableB (SA := S63) (SB := S63)) μA μB →
      ∃ μA' μB' : MixedStrategy S63,
        μA'.weights = Finsupp.mapDomain (fun U => opQ * U * opQᴴ) μA.weights ∧
        μB'.weights = Finsupp.mapDomain (fun U => opQ * U * opQᴴ) μB.weights ∧
        CompetingChains.Cournot.IsPureNash
          (mixedPayoff psiCC chickenTableA (SA := S63) (SB := S63))
          (mixedPayoff psiCC chickenTableB (SA := S63) (SB := S63)) μA' μB' ∧
        mixedPayoff psiCC chickenTableA μA' μB' = mixedPayoff psiCC chickenTableA μA μB ∧
        mixedPayoff psiCC chickenTableB μA' μB' = mixedPayoff psiCC chickenTableB μA μB) ∧
    ((∃ μ : MixedStrategy S63, RealizesRA psiCC μ) ∧ (∃ ν : MixedStrategy S63, RealizesRB psiCC ν) ∧
     ∀ μ ν : MixedStrategy S63, RealizesRA psiCC μ → RealizesRB psiCC ν →
       CompetingChains.Cournot.IsPureNash
         (mixedPayoff psiCC chickenTableA (SA := S63) (SB := S63))
         (mixedPayoff psiCC chickenTableB (SA := S63) (SB := S63)) μ ν ∧
       mixedPayoff psiCC chickenTableA μ ν = 4 ∧ mixedPayoff psiCC chickenTableB μ ν = 4) ∧
    (∑ x : Fin 2, ∑ y : Fin 2, chickenTableA x y * (1 / 2 * (1 / 2)) = 4 ∧
      ∑ x : Fin 2, ∑ y : Fin 2, chickenTableB x y * (1 / 2 * (1 / 2)) = 4) ∧
    (let EA : Fin 2 → Op := ![1, !![-Complex.I, 0; 0, Complex.I]]
     let EB : Fin 2 → Op := ![!![0, 1; -1, 0], !![0, -Complex.I; -Complex.I, 0]]
     ∃ μA μB μA' μB' : MixedStrategy S63,
       μA.weights = Finsupp.single (EA 0) (1 / 2) + Finsupp.single (EA 1) (1 / 2) ∧
       μB.weights = Finsupp.single (EB 0) (1 / 2) + Finsupp.single (EB 1) (1 / 2) ∧
       CompetingChains.Cournot.IsPureNash
         (mixedPayoff psiCC chickenTableA (SA := S63) (SB := S63))
         (mixedPayoff psiCC chickenTableB (SA := S63) (SB := S63)) μA μB ∧
       mixedPayoff psiCC chickenTableA μA μB = 5 ∧ mixedPayoff psiCC chickenTableB μA μB = 5 ∧
       μA'.weights = Finsupp.mapDomain (fun U => opQ * U * opQᴴ) μA.weights ∧
       μB'.weights = Finsupp.mapDomain (fun U => opQ * U * opQᴴ) μB.weights ∧
       StrategyEquivA (Set.univ : Set (MixedStrategy S63))
         (mixedPayoff psiCC chickenTableA (SA := S63) (SB := S63))
         (mixedPayoff psiCC chickenTableB (SA := S63) (SB := S63)) μA μA' ∧
       StrategyEquivB (Set.univ : Set (MixedStrategy S63))
         (mixedPayoff psiCC chickenTableA (SA := S63) (SB := S63))
         (mixedPayoff psiCC chickenTableB (SA := S63) (SB := S63)) μB μB') := by sorry

end EisertEntQIT.QuantumGames
