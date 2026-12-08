-- Prove2me | Theorems.hex_55.hex_0c.Thm_DIQKDCollective_step_1
-- name    : DIQKDCollective.step_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:12.030764+00:00
-- url     : https://prove2.me/theorems/550cf5fa-d0cf-5210-9303-ab5b1b5131da
-- title:
--   Proof, Step 1 — reduction to qubit mixtures: Jordan blocks of size 1 or 2, and every attack is dominated by a qubit-mixture attack
-- statement:
--   **(a) Jordan block form.** Let $A_1,A_2$ be Hermitian operators on $\mathbb C^n$ with $A_1^2=A_2^2=I$, i.e. $\pm1$-valued observables. Then there are pairwise orthogonal projectors $P_1,\dots,P_k$ of rank $1$ or $2$ with $\sum_cP_c=I$ that commute with $A_1$ and $A_2$, so that $A_j=\sum_cP_cA_jP_c$ and both observables are block-diagonal with blocks of size $1\times1$ or $2\times2$.
--
--   **(b) Reduction to qubit mixtures.** Let $\rho_{ABE}$ be a density operator on $\mathbb C^a\otimes\mathbb C^b\otimes\mathbb C^e$, and let $A_1,A_2$ (Alice) and $B_1,B_2$ (Bob) be two-outcome POVMs with outcomes $\pm1$. Then there are
--   * probabilities $p_1,\dots,p_k$,
--   * unit vectors $\psi_c\in(\mathbb C^2\otimes\mathbb C^2)_{AB}\otimes\mathbb C^4_E$, which purify the two-qubit states $\rho^c=\operatorname{Tr}_E|\psi_c\rangle\langle\psi_c|$,
--   * qubit $\pm1$-observables $A^c_1,A^c_2,B^c_1,B^c_2$,
--
--   such that:
--   * every joint distribution is unchanged: for all $i,j\in\{1,2\}$ and $x,y=\pm1$,
--   $$P(a_i=x,b_j=y)=\sum_cp_c\operatorname{Tr}\big[\rho^c(\Pi^{A^c_i}_x\otimes\Pi^{B^c_j}_y)\big];$$
--   * Eve's symmetrized Holevo quantity on $B_1$ is no larger than in the **qubit-mixture attack**, where the label $c$ is held by Eve and selects the devices' measurements:
--   $$\chi_{\mathrm{sym}}(\rho_{ABE},B_1)\le\chi_{\mathrm{sym}}\big(\textstyle\sum_cp_c|ccc\rangle\langle ccc|\otimes|\psi_c\rangle\langle\psi_c|,\;B_1^{\mathrm{mix}}\big).$$
--
--   Differences from the source:
--   - reading: "It is not restrictive to suppose that Eve sends … a mixture of two-qubit states, together with a classical ancilla (known to her)" → existence of a qubit-mixture attack with the same distributions P(a_i, b_j) for i, j ∈ {1, 2} and a symmetrized Holevo quantity on B1 at least as large; reason: this is what the argument shows: Eve learning c can only increase her information, and the statistics are unchanged
--   - reading: a classical ancilla that carries c and determines which measurements A^c_i, B^c_j are used → the label c is copied into Alice's and Bob's input spaces and into Eve's system (mixState, mixPOVM); reason: the devices read c from the ancilla; Eve holds a copy
--   - reading: projectors P_c of rank 1 or 2; reduced observables a⃗·σ⃗ → a rank-1 block is embedded in ℂ² with observable ±I; the components are qubit ±1-observables (Hermitian, square I); reason: a 1×1 block of a ±1 observable is ±1
--   - reading: A0, A1, A2 for Alice → only A1, A2, B1, B2 are carried; reason: the bound (3) involves only them; A0 plays no role in Step 1
--   - generalization: a pure state |ψ_ABE⟩ and measurements made von Neumann by adding ancillas → any density operator ρ_ABE and any two-outcome POVMs; reason: pure states and projective measurements are special cases; the paper itself dilates POVMs
--   - encoding: Eve holds a purification of ρ^c_AB → a unit vector ψ_c on (ℂ²⊗ℂ²) ⊗ ℂ⁴; reason: every two-qubit state has a purification with a 4-dimensional purifying system, and the Holevo quantity does not depend on the purification chosen
-- source:
--   Acín, Brunner, Gisin, Massar, Pironio, Scarani, Device-independent security of quantum cryptography against collective attacks, arXiv:quant-ph/0702152v2, Proof, Step 1 (p. 3)

import Mathlib
import Definitions.hex_74.hex_bf.Def_DIQKDCollective_Attack
import Definitions.hex_5a.hex_56.Def_DIQKDCollective_Qubit
import Definitions.hex_66.hex_f3.Def_DIQKDCollective_Bound

open Matrix
open scoped ComplexOrder Kronecker

namespace DIQKDCollective

/-- **Proof, Step 1** (p. 3). Reduction to qubits, in two parts.

(a) Jordan block form: two Hermitian `±1`-valued operators `A₁, A₂` on `ℂ^n` (`A_j² = I`) are
simultaneously block-diagonal with blocks of size 1 or 2: there are pairwise orthogonal
projectors `P_c` of rank 1 or 2 with `Σ_c P_c = I` commuting with `A₁` and `A₂` (so
`A_j = Σ_c P_c A_j P_c`).

(b) Every attack is dominated by a qubit-mixture attack: for every density operator `ρ_ABE`
and two-outcome POVMs `A₁, A₂, B₁, B₂` (here `A 0, A 1, B 0, B 1`) there are probabilities
`p_c`, pure states `ψ_c` on `(ℂ²⊗ℂ²)_{AB} ⊗ ℂ⁴_E` (Eve holds a purification of
`ρ^c = Tr_E |ψ_c⟩⟨ψ_c|`) and qubit `±1`-observables `A^c_i, B^c_j` such that every joint
outcome distribution `P(a_i = x, b_j = y)` equals `Σ_c p_c Tr[ρ^c (Π^{A^c_i}_x ⊗ Π^{B^c_j}_y)]`,
and Eve's symmetrized Holevo quantity on `B₁` is no larger than in the qubit-mixture attack,
where she also holds the label `c`. -/
theorem step_1 :
    (∀ (n : Type) [Fintype n] [DecidableEq n] (A₁ A₂ : Matrix n n ℂ),
      A₁.IsHermitian → A₂.IsHermitian → A₁ * A₁ = 1 → A₂ * A₂ = 1 →
      ∃ (k : ℕ) (P : Fin k → Matrix n n ℂ),
        (∀ c, (P c).IsHermitian ∧ P c * P c = P c) ∧
        (∀ c d, c ≠ d → P c * P d = 0) ∧
        ∑ c, P c = 1 ∧
        (∀ c, (P c).rank = 1 ∨ (P c).rank = 2) ∧
        (∀ c, P c * A₁ = A₁ * P c ∧ P c * A₂ = A₂ * P c)) ∧
    (∀ (a b e : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
      [Fintype e] [DecidableEq e]
      (ρ : Matrix ((a × b) × e) ((a × b) × e) ℂ) (A : Fin 2 → POVM2 a) (B : Fin 2 → POVM2 b),
      IsDensity ρ → (∀ i, IsPOVM2 (A i)) → (∀ j, IsPOVM2 (B j)) →
      ∃ (k : ℕ) (p : Fin k → ℝ) (ψ : Fin k → (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ℂ)
        (Ac Bc : Fin k → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ c, 0 ≤ p c) ∧ ∑ c, p c = 1 ∧ (∀ c, IsUnitVec (ψ c)) ∧
        (∀ c i, IsQubitObs (Ac c i)) ∧ (∀ c j, IsQubitObs (Bc c j)) ∧
        (∀ i j x y, jointProb (traceOutE ρ) (A i) (B j) x y =
          ∑ c, p c * jointProb (traceOutE (proj (ψ c))) (ofObs (Ac c i)) (ofObs (Bc c j)) x y) ∧
        chiSym ρ (B 0) ≤ chiSym (mixState p ψ) (mixPOVM (fun c => Bc c 0))) := by sorry

end DIQKDCollective
