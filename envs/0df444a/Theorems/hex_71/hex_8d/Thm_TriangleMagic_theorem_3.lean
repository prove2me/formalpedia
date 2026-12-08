-- Prove2me | Theorems.hex_71.hex_8d.Thm_TriangleMagic_theorem_3
-- name    : TriangleMagic.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:31:20.986688+00:00
-- url     : https://prove2.me/theorems/718d21e1-8686-59af-8891-d80faab7a006
-- title:
--   Theorem 3: a two-qubit state useless for single-copy single-qubit magic conversion from which multiple copies distil arbitrary single-qubit states
-- statement:
--   **Theorem 3.** There is a two-qubit density matrix $\rho$ such that
--   (a) $\rho$ cannot be converted, even probabilistically, into a single-qubit magic state by a stabilizer protocol with post-selection acting on one copy; but
--   (b) given multiple copies, $\rho$ can be used to distil arbitrary single-qubit states: for every single-qubit pure state $|\varphi\rangle$ (e.g. $|T\rangle\propto|0\rangle+e^{i\pi/4}|1\rangle$) and every $\varepsilon>0$ there are $N\ge1$ and a stabilizer protocol with post-selection mapping $\rho^{\otimes N}$ to a nonzero single-qubit output $\tau$ with fidelity $\langle\varphi|\tau|\varphi\rangle/\mathrm{Tr}\,\tau\ge1-\varepsilon$.
--
--   Differences from the source:
--   - reading: "the state can be used to distil arbitrary single-qubit magic states given multiple copies" → for every pure $|\varphi\rangle$ and $\varepsilon>0$ some $N$ and some stabilizer protocol on $\rho^{\otimes N}$ give a nonzero output of fidelity $\ge1-\varepsilon$ with $|\varphi\rangle$; reason: the paper's distillation (p. 3) outputs a state close to a pure single-qubit magic state such as $T$; fidelity $\ge1-\varepsilon$ for every $\varepsilon$ is "arbitrary accuracy"
--   - generalization: arbitrary single-qubit magic target states → every single-qubit pure target $|\varphi\rangle$, stabilizer targets included; reason: a stabilizer target is reached trivially (prepare it as an ancilla after discarding), so the statement specializes to the paper's for magic targets
--   - reading: "stabilizer operations" → the protocol class of Theorem 2 (stabilizer ancillas, Clifford unitaries, post-selected Pauli measurements, discarding); reason: the paper uses the same operations as in Theorem 2 (p. 3, Appendix B 3)
--   - encoding: the traces $\mathrm{Tr}(AB)$ of products of Hermitian operators ($\mathrm{Tr}(\rho\psi)$, $\mathrm{Tr}(\psi_i\psi_j)$, $\mathrm{Tr}\rho^2$, $\mathrm{Tr}(W\rho)$) → their real parts `ovl A B = Re Tr(A B)` (`purity ρ = ovl ρ ρ`); reason: these traces are real, so taking the real part changes no instance
-- source:
--   Liu, Haug, Ye, Liu, Roth, arXiv:2512.16777v2, Theorem 3, p. 3

import Mathlib
import Definitions.hex_76.hex_74.Def_TriangleMagic_Protocol

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical.Supplement

namespace TriangleMagic

/-- **Theorem 3** (arXiv:2512.16777v2, p. 3). There is a two-qubit state `ρ` that cannot be
converted, even probabilistically, into a single-qubit magic state by stabilizer operations from
a single copy, but from which every single-qubit pure state `|φ⟩` (in particular every magic
state such as `|T⟩`) can be distilled to any accuracy given enough copies: for every `ε > 0` some
stabilizer protocol with post-selection maps `ρ^{⊗N}` to a nonzero single-qubit output whose
fidelity with `|φ⟩` is at least `1 − ε`. -/
theorem theorem_3 :
    ∃ ρ : Mat 2, IsDensity ρ ∧ ¬ Convertible ρ ∧
      ∀ φ : Ket 1, IsUnitKet φ → ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, 1 ≤ N ∧ ∃ τ : Mat 1, StabReach (tensorPowSigma ρ N) ⟨1, τ⟩ ∧ τ ≠ 0 ∧
          1 - ε ≤ ovl τ (proj φ) / τ.trace.re := by sorry

end TriangleMagic
