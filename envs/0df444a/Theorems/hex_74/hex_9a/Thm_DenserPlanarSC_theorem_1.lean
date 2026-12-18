-- Prove2me | Theorems.hex_74.hex_9a.Thm_DenserPlanarSC_theorem_1
-- name    : DenserPlanarSC.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:17:18.07681+00:00
-- url     : https://prove2.me/theorems/749af167-81ec-5484-a652-5e59e28e56f7
-- title:
--   Theorem 1 — block-encoding $l$-local Pauli or Majorana Hamiltonians with $O(ln)$ communication and an $O(l\log n)$ compute register
-- statement:
--   There is an absolute constant $c>0$ such that for all $n\ge1$, $l\ge1$, every number $L$ of terms and all complex coefficients $\alpha_0,\dots,\alpha_{L-1}$ with $\|\alpha\|_1=\sum_j|\alpha_j|>0$:
--
--   - **(Paulis)** if each $P_j$ is an $l$-local Pauli string on $n$ qubits, and
--   - **(Majoranas)** if each $P_j$ is a product of at most $l$ Jordan–Wigner Majorana operators $\gamma_{q,0}=X_qZ_{q+1}\cdots Z_{n-1}$, $\gamma_{q,1}=Y_qZ_{q+1}\cdots Z_{n-1}$,
--
--   then there is a protocol on a compute register $C$ of $m\le c\,l\,(1+\log_2n)$ qubits and the $n$-qubit storage register $S$, with at most $c\,l\,n$ units of quantum communication between $S$ and $C$, whose unitary $U$ is a block-encoding $\mathrm{Be}[H/\|\alpha\|_1]$ of $H=\sum_j\alpha_jP_j$:
--   $$(\langle0\cdots0|_C\otimes I_S)\,U\,(|0\cdots0\rangle_C\otimes I_S)=H/\|\alpha\|_1 .$$
--   The constant $c$ does not depend on $n$, $l$, $L$ or the coefficients.
--
--   Differences from the source:
--   - reading: "$O(ln)$ quantum communication complexity between $S$ and $C$" → the number of communication steps (two-qubit unitaries on one qubit of $S$ and one of $C$) of a protocol whose other steps are arbitrary unitaries on $C$ alone or on $S$ alone; reason: the paper fixes no unit; moving or teleporting a qubit and a Bell pair are each $\Theta(1)$ such steps, which the $O(\cdot)$ absorbs
--   - reading: $C$ an $O(l\log n)$-sized compute register; $O(ln)$ → $m\le c\,l\,(1+\log_2n)$ and cost $\le c\,l\,n$ with one constant $c$ chosen before $n$, $l$, $H$; reason: $1+\log_2n$ avoids $\log_21=0$ forbidding any compute qubit at $n=1$; for $n\ge2$ it is within a factor $2$ of $\log_2n$
--   - reading: $\mathrm{Be}[H/\alpha]$ → $\mathrm{Be}[H/\|\alpha\|_1]$, $\|\alpha\|_1=\sum_j|\alpha_j|$, with the whole compute register projected on $|0\cdots0\rangle$; reason: eq. (4.8) block-encodes $H/|\alpha|_1$ by LCU and eq. (4.7) projects on all-zero strings
--   - encoding: $\alpha$ arbitrary → $\|\alpha\|_1>0$; reason: $H/\|\alpha\|_1$ is undefined when all coefficients vanish
--   - encoding: Pauli terms with signs or phases; products of Majoranas → Pauli strings without phase (phases in the complex $\alpha_j$); ordered lists of at most $l$ Majorana labels; reason: every $l$-local Pauli with phase is a complex multiple of a phase-free one, and $\|\alpha\|_1$ is unchanged
--   - encoding: $n$, $l$ → $n\ge1$, $l\ge1$; reason: a storage register and a locality are nonempty in the theorem
-- source:
--   Low, Huggins, Berry, Khattar, White, Rubin, Babbush, A Denser Planar Surface Code, arXiv:2605.30455v1, Theorem 1, p. 32 (proof pp. 32-33)

import Mathlib
import Definitions.hex_a2.hex_83.Def_DenserPlanarSC_QubitGates
import Definitions.hex_2d.hex_5b.Def_DenserPlanarSC_PauliMajorana
import Definitions.hex_ef.hex_70.Def_DenserPlanarSC_BlockEncoding
import Definitions.hex_cc.hex_85.Def_DenserPlanarSC_CommProtocol

set_option autoImplicit false

noncomputable section

open Matrix

namespace DenserPlanarSC

/-- **Theorem 1** (Communication complexity of block-encoding `l`-local Hamiltonians),
arXiv:2605.30455v1, p. 32.

There is one absolute constant `c > 0` such that for every `n ≥ 1`, `l ≥ 1`, every number `L` of
terms and every family of complex coefficients `α_j` with `‖α‖₁ = Σ_j |α_j| > 0`:

* (Paulis) if every `P_j` is an `l`-local Pauli string on `n` qubits, and
* (Majoranas) if every `P_j` is a product of at most `l` Jordan–Wigner Majorana operators on `n`
  qubits,

then there is a protocol on an `m`-qubit compute register and the `n`-qubit storage register, with
`m ≤ c·l·(1 + log₂ n)` and at most `c·l·n` communication steps, whose unitary block-encodes
`H/‖α‖₁`, `H = Σ_j α_j P_j`, on the all-zero string of the whole compute register. -/
theorem theorem_1 :
    ∃ c : ℝ, 0 < c ∧
      (∀ (n l L : ℕ), 1 ≤ n → 1 ≤ l → ∀ (α : Fin L → ℂ) (σ : Fin L → Fin n → Pauli),
        0 < coeffOneNorm α → (∀ j, IsLocalPauli l (σ j)) →
        ∃ (m : ℕ) (P : Protocol m n),
          (m : ℝ) ≤ c * l * (1 + Real.logb 2 n) ∧
          (P.commCost : ℝ) ≤ c * l * n ∧
          IsBlockEncoding P.unitary
            (((coeffOneNorm α : ℂ))⁻¹ • lcHamiltonian α (fun j => pauliString (σ j)))) ∧
      (∀ (n l L : ℕ), 1 ≤ n → 1 ≤ l → ∀ (α : Fin L → ℂ) (γ : Fin L → List (Fin n × Bool)),
        0 < coeffOneNorm α → (∀ j, (γ j).length ≤ l) →
        ∃ (m : ℕ) (P : Protocol m n),
          (m : ℝ) ≤ c * l * (1 + Real.logb 2 n) ∧
          (P.commCost : ℝ) ≤ c * l * n ∧
          IsBlockEncoding P.unitary
            (((coeffOneNorm α : ℂ))⁻¹ • lcHamiltonian α (fun j => majoranaProduct (γ j)))) := by sorry

end DenserPlanarSC
