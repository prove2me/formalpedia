-- Prove2me | Theorems.hex_69.hex_9b.Thm_DupuisDecoupling_Decoupling_lemma_3_4
-- name    : DupuisDecoupling.Decoupling.lemma_3_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T12:05:12.628686+00:00
-- url     : https://prove2.me/theorems/699b10c6-3b81-55c4-a718-700e91797fa8
-- title:
--   Lemma 3.4 — Haar twirl $\mathbb E(M)=\alpha\mathbb I^{AA'}+\beta F^A$
-- statement:
--   For $M\in L(A^{\otimes2})$ let $\mathbb E(M)=\int_{\mathbb U(A)}(U^{\otimes2}\cdot M)\,dU$ over the normalized Haar measure. There are $\alpha,\beta\in\mathbb C$ with $\mathrm{Tr}[M]=\alpha|A|^2+\beta|A|$ and $\mathrm{Tr}[MF]=\alpha|A|+\beta|A|^2$, and for every such pair $\mathbb E(M)=\alpha\mathbb I^{AA'}+\beta F^A$.
--
--   Differences from the source:
--   - reading: "where α and β are such that Tr[M] = α|A|² + β|A| and Tr[MF] = α|A| + β|A|²" → such α, β exist, and every pair satisfying both equations gives E(M) = αI + βF; reason: for |A| ≥ 2 the pair is unique; for |A| = 1 the equations coincide and every solution gives E(M) = M = (α + β)I
--   - encoding: operator-valued integral ∫ U^{⊗2} · M dU → entrywise Bochner integral against the normalized Haar measure on Matrix.unitaryGroup A ℂ; reason: a matrix integral is computed entrywise; same value
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Lemma 3.4, p. 36

import Mathlib
import Definitions.hex_3f.hex_33.Def_DupuisDecoupling_Decoupling_Entropies
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace DupuisDecoupling.Decoupling

/-- **Lemma 3.4** (p. 36). For `M ∈ L(A^{⊗2})`, `𝔼(M) = ∫_{U(A)} (U^{⊗2} · M) dU` (entrywise
integral against the normalized Haar measure on the unitary group of `A`) equals
`α I^{AA'} + β F^A` whenever `Tr[M] = α|A|² + β|A|` and `Tr[MF] = α|A| + β|A|²`; such `α, β`
exist. -/
theorem lemma_3_4 {A : Type} [Fintype A] [DecidableEq A] (M : Matrix (A × A) (A × A) ℂ) :
    (∃ α β : ℂ, M.trace = α * (Fintype.card A : ℂ) ^ 2 + β * (Fintype.card A : ℂ) ∧
        (M * swapOp A).trace = α * (Fintype.card A : ℂ) + β * (Fintype.card A : ℂ) ^ 2) ∧
    ∀ α β : ℂ, M.trace = α * (Fintype.card A : ℂ) ^ 2 + β * (Fintype.card A : ℂ) →
      (M * swapOp A).trace = α * (Fintype.card A : ℂ) + β * (Fintype.card A : ℂ) ^ 2 →
      (Matrix.of fun p q => ∫ U, conjTwo (U : Matrix A A ℂ) M p q
          ∂(QAdvFew.PoQOracle.Supplement.haarU A)) =
        α • (1 : Matrix (A × A) (A × A) ℂ) + β • swapOp A := by sorry

end DupuisDecoupling.Decoupling
