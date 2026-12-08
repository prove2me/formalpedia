-- Prove2me | Theorems.hex_c7.hex_68.Thm_EmbSelfTest_theorem_3_6
-- name    : EmbSelfTest.theorem_3_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:39:35.623664+00:00
-- url     : https://prove2.me/theorems/c768614a-388f-5355-84b7-44482b8b6052
-- title:
--   Theorem 3.6 — tilted CHSH at α = 1/√2: value 3/√17, commuting operator self-test, M_2(ℂ) local algebras
-- statement:
--   For the tilted CHSH variant $G_{tCHSH}(1/\sqrt2)$ ($\beta=2/\sqrt{17}$):
--   1. its commuting operator value $3/\sqrt{17}$ is attained by some commuting operator strategy, and all optimal strategies have the same correlation $p$;
--   2. $p$ is a commuting operator self-test;
--   3. in the cyclic restriction of any optimal strategy, Alice's and Bob's measurement operators generate local copies of $M_2(\mathbb C)$;
--   4. in any optimal GNS representation (any optimal cyclic model $(H,M,N,\Omega)$) there are full systems of $2\times2$ matrix units $E^A_{ij}\in C^*(\{M^x_a\})$, $E^B_{ij}\in C^*(\{N^y_b\})$ with
--   $$E^A_{00}\Omega=E^B_{00}\Omega,\quad E^B_{10}\Omega=\tfrac1{\sqrt2}E^A_{01}\Omega,\quad E^A_{10}\Omega=\tfrac1{\sqrt2}E^B_{01}\Omega,\quad\pi(q^{(0)}_0)\Omega=E^B_{00}\Omega,$$
--   where $\pi(q^{(0)}_0)=N^0_0$ is Bob's effect for question $0$, answer $0$.
--
--   Differences from the source:
--   - reading: 'in any optimal GNS representation … where E_ij are the 2 × 2 matrix units' (clause (4)) → for every optimal cyclic model there exist full systems of 2 × 2 matrix units in C*(Alice) and C*(Bob) with the four relations; reason: as in Theorem 3.3; the proof (p. 16) exhibits them: E^A_00 = (1 + C_0)/2, E^A_01 = E^A_00 C_1, E^B_00 = (1 + B_0)/2, E^B_01 = E^B_00 B_1
--   - reading: 'achieved by a unique optimal correlation p' and 'local copies of M_2(C)' (clauses (1), (3)) → existence of an optimal strategy plus uniqueness of its correlation; C*(restricted local operators) ≃⋆ M_2(ℂ) for every cyclic restriction of every optimal strategy; reason: as in Theorem 3.3
--   - encoding: G_tCHSH(α) at α = 1/√2 → tchshGame β at β = 2/√17 (tchshHalf); reason: the paper states that α = 1/√2 yields β = 2/√17 (p. 13); the game depends on α only through β
--   - encoding: ω_qc(G) = supremum of the expected score over commuting operator strategies; optimal = attaining ω_qc → qcValue G = sSup of score G S.corr over models S in universe u; S.IsOptimal G :⇔ score G S.corr = qcValue G; reason: same supremum; the set is nonempty and bounded for the games used
--   - encoding: the universal C*-algebra A_POVM^(X,A) ⊗max A_POVM^(Y,B) with generators m^x_a ⊗ 1, 1 ⊗ n^y_b → any unital C*-algebra (C, m, n) with the universal property IsPOVMMaxTensor (commuting POVM families, universal for commuting POVM pairs in unital C*-algebras of the same universe); m^x_a ⊗ n^y_b = m^x_a n^y_b; reason: Mathlib has no universal C*-algebras or maximal tensor products; any two presentations are canonically isomorphic, so no instance changes
--   - encoding: Hilbert spaces of arbitrary dimension → Hilbert spaces (and presentations) in one fixed universe u; the statement is universe-polymorphic; reason: Lean needs a universe for the type of a Hilbert space; every universe contains spaces of every cardinality relevant to the statement
-- source:
--   Connor Paddock, Simon Schmidt, A commuting operator self-test for exact entanglement embezzlement, arXiv:2609.38083v2, Theorem 3.6, p. 13

import Mathlib
import Definitions.hex_f9.hex_8e.Def_EmbSelfTest_POVMAlg
import Definitions.hex_d2.hex_2a.Def_EmbSelfTest_EmbGame

namespace EmbSelfTest

open scoped InnerProductSpace

universe u

/-- Theorem 3.6 (arXiv:2609.38083v2, p. 13). For the tilted CHSH variant `G_tCHSH(1/√2)`
(`β = 2/√17`):
(1) its commuting operator value `3/√17` is attained, and all optimal strategies have one
correlation `p`;
(2) `p` is a commuting operator self-test;
(3) in the cyclic restriction of any optimal strategy, Alice's and Bob's measurement operators
generate local copies of `M_2(ℂ)`;
(4) in any optimal GNS representation (every optimal cyclic model) there are systems of `2 × 2`
matrix units `E^A_ij` in Alice's and `E^B_ij` in Bob's local algebra with
`E^A_00 Ω = E^B_00 Ω`, `E^B_10 Ω = (1/√2) E^A_01 Ω`, `E^A_10 Ω = (1/√2) E^B_01 Ω` and
`π(q^(0)_0) Ω = E^B_00 Ω`. -/
theorem theorem_3_6 :
    qcValue.{u} tchshHalf = 3 / Real.sqrt 17 ∧
    ∃ p : Correlation (Fin 2) (Fin 2) (Fin 2) (Fin 2),
      ((∃ S : COModel.{u} (Fin 2) (Fin 2) (Fin 2) (Fin 2), S.IsOptimal tchshHalf ∧ S.corr = p) ∧
        ∀ S : COModel.{u} (Fin 2) (Fin 2) (Fin 2) (Fin 2), S.IsOptimal tchshHalf → S.corr = p) ∧
      IsCOSelfTest.{u} p ∧
      (∀ S S' : COModel.{u} (Fin 2) (Fin 2) (Fin 2) (Fin 2), S.IsOptimal tchshHalf →
        IsCyclicRestrictionOf S' S →
        Nonempty (cstar S'.aliceOps ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) ∧
        Nonempty (cstar S'.bobOps ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)) ∧
      (∀ S : COModel.{u} (Fin 2) (Fin 2) (Fin 2) (Fin 2), S.IsOptimal tchshHalf → S.IsCyclic →
        ∃ EA EB : Fin 2 → Fin 2 → (S.H →L[ℂ] S.H),
          IsFullMatrixUnits EA ∧ IsFullMatrixUnits EB ∧
          (∀ i j, EA i j ∈ cstar S.aliceOps) ∧ (∀ i j, EB i j ∈ cstar S.bobOps) ∧
          EA 0 0 S.ψ = EB 0 0 S.ψ ∧
          EB 1 0 S.ψ = ((1 / Real.sqrt 2 : ℝ) : ℂ) • EA 0 1 S.ψ ∧
          EA 1 0 S.ψ = ((1 / Real.sqrt 2 : ℝ) : ℂ) • EB 0 1 S.ψ ∧
          S.N 0 0 S.ψ = EB 0 0 S.ψ) := by sorry

end EmbSelfTest
