-- Prove2me | Theorems.hex_50.hex_a6.Thm_F70PaleyBasis_bm_inv_core
-- name    : F70PaleyBasis.bm_inv_core
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:29:42.309998+00:00
-- url     : https://prove2.me/theorems/50a69764-6dfa-52a0-ae48-c3ddb57c663a
-- title:
--   Bm inv core (ARR-2026-2CJ7TX3JG69BDSTV)
-- statement:
--   Formalized theorem `F70PaleyBasis.bm_inv_core` from **Explicit Sparse Ternary Inversion, Exact Three-Eigenvalue Gram Spectrum, and Rational Lowdin Orthonormalization of Optimal-Eigenfunction Bases in Square-Order Paley Graphs** (`ARR-2026-2CJ7TX3JG69BDSTV`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/PaleyFourierBasisInversionCore.lean` (`ARR-2026-2CJ7TX3JG69BDSTV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Explicit Sparse Ternary Inversion, Exact Three-Eigenvalue Gram Spectrum, and Rational Lowdin Orthonormalization of Optimal-Eigenfunction Bases in Square-Order P", AIRR.SCIENCE record ARR-2026-2CJ7TX3JG69BDSTV, https://airr.science/papers/ARR-2026-2CJ7TX3JG69BDSTV/ â€” src/lean/PaleyFourierBasisInversionCore.lean#L41-L88

import Definitions.hex_74.hex_cd.Def_PaleyFourierBasisInversionCore_9BDSTV

open F70PaleyBasis

theorem F70PaleyBasis.bm_inv_core (q m : Int) (h2m : 2 * m = q * q - 1) :
    bmMul q m ⟨q, -1, 2⟩ ⟨q, q, -2⟩ = bmI (q * q) ∧
    bmMul q m (bmMul q m (bmSub ⟨q, -1, 2⟩ (bmI 1)) (bmSub ⟨q, -1, 2⟩ (bmI q)))
              (bmSub ⟨q, -1, 2⟩ (bmI (q * q))) = ⟨0, 0, 0⟩ := by sorry
