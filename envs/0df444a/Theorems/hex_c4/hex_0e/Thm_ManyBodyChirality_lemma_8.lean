-- Prove2me | Theorems.hex_c4.hex_0e.Thm_ManyBodyChirality_lemma_8
-- name    : ManyBodyChirality.lemma_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:02.544483+00:00
-- url     : https://prove2.me/theorems/c40e1b87-5593-519d-b3af-877d088653a1
-- title:
--   Lemma 8 — strong symmetries extend to every extension $\tau_{AR}$
-- statement:
--   Let the unitary $Q_A$ be a strong symmetry of $\rho_A$ ($Q_A\rho_A=\rho_A=\rho_AQ_A^\dagger$). Then for every state $\tau_{AR}$ with $\mathrm{Tr}_R\tau_{AR}=\rho_A$, the operator $Q_A\otimes I_R$ is a strong symmetry of $\tau_{AR}$:
--   $$(Q_A\otimes I_R)\,\tau_{AR}=\tau_{AR}=\tau_{AR}\,(Q_A\otimes I_R)^\dagger .$$
--
--   This lets the LU argument of Section 3 run on $\rho\otimes|0\rangle\langle0|$, i.e. for LO maps.
--
--   Differences from the source:
--   - reading: an extension $\tau_{AR}$ of $\rho_A$ → a state ($\tau_{AR}\succeq0$, $\mathrm{Tr}\,\tau_{AR}=1$) with $\mathrm{Tr}_R\tau_{AR}=\rho_A$; reason: the meaning of extension (p. 32)
-- source:
--   Ellison, Lee, Li, Moharramipour, Panahi, Yoshida, Many-body chirality of topological stabilizer states, arXiv:2606.20472v1, p. 32, Lemma 8, eq. (119)

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_9a.hex_bf.Def_ManyBodyChirality_Purification

open Matrix
open scoped ComplexOrder

namespace ManyBodyChirality

/-- **Lemma 8 (Strong symmetry extension)** (arXiv:2606.20472v1, p. 32, eq. (119)). Let the
unitary `Q_A` be a strong symmetry of `ρ_A` (`Q_A ρ_A = ρ_A = ρ_A Q_A†`). Then for every state
`τ_{AR}` with `Tr_R τ_{AR} = ρ_A`, `Q_A ⊗ I_R` is a strong symmetry of `τ_{AR}`:
`(Q_A ⊗ I_R) τ_{AR} = τ_{AR} = τ_{AR} (Q_A ⊗ I_R)†`. -/
theorem lemma_8 {A R : Type} [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R]
    (ρA QA : Matrix A A ℂ) (hQ : IsStrongSym QA ρA)
    (τ : Matrix (A × R) (A × R) ℂ) (hτ : τ.PosSemidef) (hτr : τ.trace = 1)
    (hmarg : WildeQIT.partialTraceRight τ = ρA) :
    IsStrongSym (Matrix.kronecker QA (1 : Matrix R R ℂ)) τ := by sorry

end ManyBodyChirality
