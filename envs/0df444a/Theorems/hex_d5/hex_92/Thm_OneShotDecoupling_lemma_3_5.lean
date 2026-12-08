-- Prove2me | Theorems.hex_d5.hex_92.Thm_OneShotDecoupling_lemma_3_5
-- name    : OneShotDecoupling.lemma_3_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:25.775914+00:00
-- url     : https://prove2.me/theorems/d5924155-99c4-59e0-abf0-3966e71f5ef9
-- title:
--   Lemma 3.5 — Haar twirl $\int U^{\otimes2}M(U^\dagger)^{\otimes2}dU=\alpha\mathbb 1+\beta F$
-- statement:
--   For $M\in\mathcal L(\mathcal H_A^{\otimes2})$, $\mathbb E(M)=\int_{\mathbb U(A)}U^{\otimes2}M(U^\dagger)^{\otimes2}\,dU=\alpha\,\mathbb 1_{AA'}+\beta\,F_A$, where $F_A$ swaps the two copies of $A$, $\alpha,\beta$ satisfy $\operatorname{Tr}M=\alpha|A|^2+\beta|A|$ and $\operatorname{Tr}[MF]=\alpha|A|+\beta|A|^2$, and $dU$ is the normalized Haar measure. Stated as: such $\alpha,\beta\in\mathbb C$ exist, and every such pair gives the identity (entry by entry).
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H_A (Sec. 2.1 standing assumption) → C^A for a finite type A; operators Matrix A A C, bipartite operators on A × B (Kronecker order); reason: every finite-dimensional Hilbert space is isometric to C^d and all quantities are basis independent; same instances
--   - encoding: ∫ dU over the normalized Haar measure on the full unitary group of H_A → Bochner integral against the published haarU A (Mathlib Haar measure on Matrix.unitaryGroup A C normalized to total mass 1); reason: the integrand is continuous on a compact group, hence integrable; same value
--   - reading: "α and β are such that Tr M = α|A|² + β|A| and Tr[MF] = α|A| + β|A|²" → existence of a solution (α, β) and the identity for every solution; reason: for |A| ≥ 2 the solution is unique; for |A| = 1, 𝟙 = F and every solution gives the same α + β
--   - encoding: matrix-valued integral ∫ U^{⊗2} M (U†)^{⊗2} dU → the integral of every matrix entry; reason: a matrix integral is computed entrywise; same value
-- source:
--   Dupuis, Berta, Wullschleger, Renner, One-Shot Decoupling, arXiv:1012.6044v3, Lemma 3.5, p. 11

import Mathlib
import Definitions.hex_35.hex_e8.Def_OneShotDecoupling_Basic
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

namespace OneShotDecoupling

/-- **Lemma 3.5**, p. 11, (32). For `M ∈ L(H_A^{⊗2})`,
`𝔼(M) = ∫_{𝕌(A)} U^{⊗2} M (U†)^{⊗2} dU = α·𝟙_{AA'} + β·F_A`, where `α, β` are such that
`Tr M = α|A|² + β|A|` and `Tr[M F] = α|A| + β|A|²`, and `dU` is the normalized Haar measure.
Stated as: such `α, β` exist, and for every such pair the identity holds (entrywise, i.e. the
matrix-valued integral). -/
theorem lemma_3_5 {A : Type} [Fintype A] [DecidableEq A] (M : Matrix (A × A) (A × A) ℂ) :
    (∃ α β : ℂ, M.trace = α * (Fintype.card A : ℂ) ^ 2 + β * (Fintype.card A : ℂ) ∧
        (M * swapOp A).trace = α * (Fintype.card A : ℂ) + β * (Fintype.card A : ℂ) ^ 2) ∧
    ∀ α β : ℂ, M.trace = α * (Fintype.card A : ℂ) ^ 2 + β * (Fintype.card A : ℂ) →
      (M * swapOp A).trace = α * (Fintype.card A : ℂ) + β * (Fintype.card A : ℂ) ^ 2 →
      ∀ i j, ∫ U, (((U : Matrix A A ℂ) ⊗ₖ (U : Matrix A A ℂ)) * M *
          ((U : Matrix A A ℂ) ⊗ₖ (U : Matrix A A ℂ))ᴴ) i j ∂(QAdvFew.PoQOracle.Supplement.haarU A)
        = (α • (1 : Matrix (A × A) (A × A) ℂ) + β • swapOp A) i j := by sorry

end OneShotDecoupling
