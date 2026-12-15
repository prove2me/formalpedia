-- Prove2me | Theorems.hex_b4.hex_55.Thm_DupuisDecoupling_Decoupling_lemma_3_6
-- name    : DupuisDecoupling.Decoupling.lemma_3_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T12:05:09.803003+00:00
-- url     : https://prove2.me/theorems/b45547f8-5d4e-549f-a5e1-57d6b3896f8d
-- title:
--   Lemma 3.6 — $\|M\|_1\le\sqrt{\mathrm{Tr}[\sigma]\,\mathrm{Tr}[\sigma^{-1/4}M\sigma^{-1/2}M^\dagger\sigma^{-1/4}]}$ and its Hermitian form
-- statement:
--   Let $M\in L(A)$ and $\sigma\in\mathrm{Pos}(A)$ positive definite. Then $\|M\|_1\le\sqrt{\mathrm{Tr}[\sigma]\,\mathrm{Tr}[\sigma^{-1/4}M\sigma^{-1/2}M^\dagger\sigma^{-1/4}]}$ (3.20), and if $M$ is Hermitian, $\|M\|_1\le\sqrt{\mathrm{Tr}[\sigma]\,\mathrm{Tr}[(\sigma^{-1/4}M\sigma^{-1/4})^2]}$ (3.21).
--
--   Differences from the source:
--   - encoding: the traces under the square roots → their real parts; reason: both traces are real and nonnegative (σ^{−1/4} M σ^{−1/2} M† σ^{−1/4} ≥ 0; (σ^{−1/4}Mσ^{−1/4})² ≥ 0 for Hermitian M); same value
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Lemma 3.6, p. 37

import Mathlib
import Definitions.hex_3f.hex_33.Def_DupuisDecoupling_Decoupling_Entropies
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace DupuisDecoupling.Decoupling

/-- **Lemma 3.6** (p. 37). For any `M ∈ L(A)` and positive definite `σ ∈ Pos(A)`,
`‖M‖₁ ⩽ √(Tr[σ] Tr[σ^{−1/4} M σ^{−1/2} M† σ^{−1/4}])` (3.20); if `M` is Hermitian,
`‖M‖₁ ⩽ √(Tr[σ] Tr[(σ^{−1/4} M σ^{−1/4})²])` (3.21). -/
theorem lemma_3_6 {A : Type} [Fintype A] [DecidableEq A] (M σ : Matrix A A ℂ) (hσ : σ.PosDef) :
    WildeQIT.traceNorm M ≤ Real.sqrt (σ.trace.re *
        (rpowM σ (-1 / 4) * M * rpowM σ (-1 / 2) * Mᴴ * rpowM σ (-1 / 4)).trace.re) ∧
      (M.IsHermitian → WildeQIT.traceNorm M ≤ Real.sqrt (σ.trace.re *
        ((rpowM σ (-1 / 4) * M * rpowM σ (-1 / 4)) ^ 2).trace.re)) := by sorry

end DupuisDecoupling.Decoupling
