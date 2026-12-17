-- Prove2me | Theorems.hex_60.hex_40.Thm_GongMSD_proposition_3_3
-- name    : GongMSD.proposition_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:21:37.402368+00:00
-- url     : https://prove2.me/theorems/6040a120-8bf4-5ae1-a3a4-4ccf80369bb4
-- title:
--   Proposition 3.3 (corrected: index set $\mathbb F_2^s$) — twirling over $M_a=UX^aU^\dagger$ diagonalizes every state in the basis $|A_a\rangle$
-- statement:
--   Let $U$ be a diagonal $s$-qubit operator in the third level of the Clifford hierarchy, $M_a=UX^aU^\dagger$ and $|A_a\rangle=Z^aU|+\rangle^{\otimes s}$ for $a\in\mathbb F_2^s$. For every density matrix $\rho$, $\frac1{2^s}\sum_{a\in\mathbb F_2^s}M_a\rho M_a^\dagger=\sum_{a\in\mathbb F_2^s}\rho_a|A_a\rangle\langle A_a|$ with $\rho_a=\langle A_a|\rho|A_a\rangle$.
--
--   Differences from the source:
--   - correction: "its twirl with respect to $(M_a)_{a\in\mathbb F_2}$ … $=\sum\rho_a|A_a\rangle\langle A_a|A_a$" → index set $\mathbb F_2^s$ and no trailing $A_a$; reason: typo: $M_a$ is defined for $a\in\mathbb F_2^s$ and the twirl average is over $\mathbb F_2^s$; the proof's last line (p. 15) has $\sum_a\rho_{aa}|A_a\rangle\langle A_a|$; no case is excluded
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Proposition 3.3, p. 14

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators ComplexOrder

namespace GongMSD

/-- **Proposition 3.3** (twirling; arXiv:2608.09727v1, p. 14, corrected index set). Let `U` be a
diagonal third-level `s`-qubit operator, `M_a = U X^a U†` and `|A_a⟩ = Z^a U |+⟩^{⊗s}` for
`a ∈ F_2^s`. For every density matrix `ρ`,
`2^{-s} Σ_{a ∈ F_2^s} M_a ρ M_a† = Σ_{a ∈ F_2^s} ⟨A_a|ρ|A_a⟩ |A_a⟩⟨A_a|`. -/
theorem proposition_3_3 (s : ℕ) (U : QOp (Fin s)) (hdiag : U.IsDiag)
    (h3 : U ∈ cliffordLevel (Fin s) 3) (ρ : QOp (Fin s)) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    let plus : QBits (Fin s) → ℂ := fun _ => ((Real.sqrt (2 ^ s) : ℝ) : ℂ)⁻¹
    let A : QBits (Fin s) → QBits (Fin s) → ℂ := fun a => pauliZ a *ᵥ (U *ᵥ plus)
    let M : QBits (Fin s) → QOp (Fin s) := fun a => U * pauliX a * star U
    ((2 : ℂ) ^ s)⁻¹ • ∑ a, M a * ρ * star (M a) =
      ∑ a, (star (A a) ⬝ᵥ (ρ *ᵥ A a)) • Matrix.vecMulVec (A a) (star (A a)) := by sorry

end GongMSD
