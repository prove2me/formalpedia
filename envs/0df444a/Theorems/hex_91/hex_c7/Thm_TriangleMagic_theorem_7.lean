-- Prove2me | Theorems.hex_91.hex_c7.Thm_TriangleMagic_theorem_7
-- name    : TriangleMagic.theorem_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:31:22.347217+00:00
-- url     : https://prove2.me/theorems/91c7f8ff-2284-5eb6-aab9-3192e7f312e1
-- title:
--   Theorem 7: some magic state is not detected by any magic witness of the form $\alpha I-|\psi\rangle\langle\psi|$
-- statement:
--   **Theorem 7.** There are $n\ge1$ and an $n$-qubit magic state $\rho\notin\mathrm{STAB}_n$ that no fidelity-type magic witness detects: for every real $\alpha$ and every unit vector $\psi$ such that $W=\alpha I-|\psi\rangle\langle\psi|$ is a magic witness ($\mathrm{Tr}(W\sigma)\ge0$ for all $\sigma\in\mathrm{STAB}_n$), $\mathrm{Tr}(W\rho)\ge0$.
--
--   Differences from the source:
--   - reading: "any magic witness of the form $\alpha I-|\psi\rangle\langle\psi|$" → every real $\alpha$ and unit vector $\psi$ with $\alpha I-|\psi\rangle\langle\psi|$ nonnegative on $\mathrm{STAB}_n$ (E1), magic or stabilizer $\psi$; reason: (E1) is the paper's witness condition; quantifying over every such $W$ (not only magic $\psi$ with the optimal $\alpha$) is the claim "cannot be detected by any"
--   - reading: "There exist magic states" → there are $n\ge1$ and an $n$-qubit density matrix outside $\mathrm{STAB}_n$; reason: the existential is over the qubit number as well (the construction uses $d>2$)
--   - encoding: the traces $\mathrm{Tr}(AB)$ of products of Hermitian operators ($\mathrm{Tr}(\rho\psi)$, $\mathrm{Tr}(\psi_i\psi_j)$, $\mathrm{Tr}\rho^2$, $\mathrm{Tr}(W\rho)$) → their real parts `ovl A B = Re Tr(A B)` (`purity ρ = ovl ρ ρ`); reason: these traces are real, so taking the real part changes no instance
-- source:
--   Liu, Haug, Ye, Liu, Roth, arXiv:2512.16777v2, Theorem 7, p. 5

import Mathlib
import Definitions.hex_e1.hex_21.Def_TriangleMagic_Witness

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical.Supplement

namespace TriangleMagic

/-- **Theorem 7** (arXiv:2512.16777v2, p. 5). There are magic states that no magic witness of the
form `αI − |ψ⟩⟨ψ|` detects. -/
theorem theorem_7 :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ ρ : Mat n, IsDensity ρ ∧ ρ ∉ (STAB : Set (Mat n)) ∧
      ∀ (α : ℝ) (ψ : Ket n), IsUnitKet ψ →
        IsMagicWitness ((α : ℂ) • (1 : Mat n) - proj ψ) →
        0 ≤ ovl ((α : ℂ) • (1 : Mat n) - proj ψ) ρ := by sorry

end TriangleMagic
