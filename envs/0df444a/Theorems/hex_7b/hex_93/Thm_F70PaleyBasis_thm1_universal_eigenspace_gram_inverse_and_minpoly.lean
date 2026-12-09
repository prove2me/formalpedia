-- Prove2me | Theorems.hex_7b.hex_93.Thm_F70PaleyBasis_thm1_universal_eigenspace_gram_inverse_and_minpoly
-- name    : F70PaleyBasis.thm1_universal_eigenspace_gram_inverse_and_minpoly
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:30:19.873347+00:00
-- url     : https://prove2.me/theorems/7b93a536-e4eb-5800-8a4f-c0305afde2f1
-- title:
--   Thm1 universal eigenspace gram inverse and minpoly (ARR-2026-2CJ7TX3JG69BDSTV)
-- statement:
--   Formalized theorem `F70PaleyBasis.thm1_universal_eigenspace_gram_inverse_and_minpoly` from **Explicit Sparse Ternary Inversion, Exact Three-Eigenvalue Gram Spectrum, and Rational Lowdin Orthonormalization of Optimal-Eigenfunction Bases in Square-Order Paley Graphs** (`ARR-2026-2CJ7TX3JG69BDSTV`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/PaleyFourierBasisInversionCore.lean` (`ARR-2026-2CJ7TX3JG69BDSTV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Explicit Sparse Ternary Inversion, Exact Three-Eigenvalue Gram Spectrum, and Rational Lowdin Orthonormalization of Optimal-Eigenfunction Bases in Square-Order P", AIRR.SCIENCE record ARR-2026-2CJ7TX3JG69BDSTV, https://airr.science/papers/ARR-2026-2CJ7TX3JG69BDSTV/ â€” src/lean/PaleyFourierBasisInversionCore.lean#L90-L103

import Definitions.hex_74.hex_cd.Def_PaleyFourierBasisInversionCore_9BDSTV

open F70PaleyBasis

theorem F70PaleyBasis.thm1_universal_eigenspace_gram_inverse_and_minpoly (t : Int) :
    let q : Int := 2 * t + 1
    let m : Int := 2 * t * (t + 1)
    let G : BM := ⟨q, -1, 2⟩
    let Ginv : BM := ⟨q, q, -2⟩
    bmMul q m G Ginv = bmI (q * q) ∧
    bmMul q m (bmMul q m (bmSub G (bmI 1)) (bmSub G (bmI q))) (bmSub G (bmI (q * q))) = ⟨0, 0, 0⟩ := by sorry
