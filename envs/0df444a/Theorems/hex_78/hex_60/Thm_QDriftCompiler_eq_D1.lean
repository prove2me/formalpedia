-- Prove2me | Theorems.hex_78.hex_60.Thm_QDriftCompiler_eq_D1
-- name    : QDriftCompiler.eq_D1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:21.632673+00:00
-- url     : https://prove2.me/theorems/7860f621-0932-57f9-9d60-aa981c5643a7
-- title:
--   Eq. (D1) — controlled-$e^{iHt}=\exp(i(|1\rangle\langle1|\otimes H)t)$, $H'=\sum_jh_jH'_j$, $\|H'_j\|=\|H_j\|$
-- statement:
--   On $\mathbb C^2\otimes\mathbb C^d$ with the control qubit first: (1) for every Hermitian $H$ and real $t$, $|0\rangle\langle0|\otimes1+|1\rangle\langle1|\otimes e^{iHt}=\exp(i(|1\rangle\langle1|\otimes H)t)$; (2) for all weights $h_j$ and terms $H_j$, $|1\rangle\langle1|\otimes\sum_jh_jH_j=\sum_jh_jH'_j$ with $H'_j=|1\rangle\langle1|\otimes H_j$, so $H'$ has the same weights, $\lambda$ and $L$ as $H$; (3) $\||1\rangle\langle1|\otimes A\|=\|A\|$ for every $A$, so $\|H_j\|=1$ implies $\|H'_j\|=1$.
--
--   Differences from the source:
--   - generalization: ‖H_j‖ = 1 implies ‖|1⟩⟨1| ⊗ H_j‖ = 1 → ‖|1⟩⟨1| ⊗ A‖ = ‖A‖ for every operator A; reason: the equality of norms gives the source's implication at A = H_j
--   - generalization: the decomposition H' = Σ_j h_j H'_j for the paper's positive weights → for every L, every real weights h and every terms Hs; reason: the identity is linear; the paper's data are a special case
--   - encoding: 'λ = Σ_j |h_j| and L are unchanged' → H' is written with the same weight function h : Fin L → ℝ; reason: λ and L are functions of h alone, so they are unchanged by construction
--   - reading: |1⟩⟨1| ⊗ H, controlled-exp(iHt) → control qubit as the first tensor factor (Kronecker product proj1 ⊗ₖ H), controlled U = |0⟩⟨0| ⊗ 1 + |1⟩⟨1| ⊗ U; reason: the paper writes the control factor first
--   - generalization: system ℂ^d with d ≥ 1 (pp. 2, 5) → any d : ℕ (d = 0 allowed); reason: at d = 0 every operator space is zero and the statement holds trivially; every d ≥ 1 is a source instance, so it specializes to the source
-- source:
--   arXiv:1811.08017v2, Eq. (D1) (controlled evolution) (p. 8)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels

open scoped Matrix ComplexOrder Kronecker ENNReal

noncomputable section

namespace QDriftCompiler

open QAlgorithms

/-- arXiv:1811.08017v2, Eq. (D1) (p. 8): on `ℂ² ⊗ ℂ^d` (control first),
controlled-`e^{iHt}` `= |0⟩⟨0| ⊗ 1 + |1⟩⟨1| ⊗ e^{iHt} = exp(i(|1⟩⟨1| ⊗ H)t)` for every Hermitian
`H` and real `t`; `H' = |1⟩⟨1| ⊗ (Σ_j h_jH_j) = Σ_j h_j H'_j` with `H'_j = |1⟩⟨1| ⊗ H_j`; and
`‖|1⟩⟨1| ⊗ A‖ = ‖A‖`, so `‖H'_j‖ = ‖H_j‖` and the weights `h_j`, `λ` and `L` are unchanged. -/
theorem eq_D1 {d : ℕ} :
    (∀ (H : Op d), H.IsHermitian → ∀ t : ℝ,
      controlled (NormedSpace.exp (((t : ℂ) * Complex.I) • H)) =
        NormedSpace.exp (((t : ℂ) * Complex.I) • (proj1 ⊗ₖ H))) ∧
    (∀ (L : ℕ) (h : Fin L → ℝ) (Hs : Fin L → Op d),
      proj1 ⊗ₖ hamiltonian h Hs = hamiltonian h (fun j => proj1 ⊗ₖ Hs j)) ∧
    (∀ A : Op d, opNorm (proj1 ⊗ₖ A) = opNorm A) := by sorry

end QDriftCompiler
