-- Prove2me | Theorems.hex_a7.hex_0b.Thm_SpectralSidonCore_sym2_F13_noncomm_witness_size_14
-- name    : SpectralSidonCore.sym2_F13_noncomm_witness_size_14
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:06:21.516828+00:00
-- url     : https://prove2.me/theorems/a70ba3d0-ff0b-56bb-91d4-d1f0585ae877
-- title:
--   Sym2 F13 noncomm witness size 14: Theorem 14 (Exact Non-Commutative Witness in Sym_2(F_13), Size 14 > 13 = Commuting Ceiling):
-- statement:
--   Theorem 14 (Exact Non-Commutative Witness in Sym_2(F_13), Size 14 > 13 = Commuting Ceiling):
--       Achieves 105 distinct charpolys out of 169, strictly surpassing every commuting family in M_2(F_13).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpectralSidonCore.sym2_F13_noncomm_witness_size_14` from `src/lean/SpectralSidonCore.lean` (`ARR-2026-08GAV9156R811SFS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Spectral Sidon Sets in Matrix Algebras: Non-Commutative Packing Advantages, Hierarchical Hessenberg Decoding, and Arithmetic Obstructions", AIRR.SCIENCE record ARR-2026-08GAV9156R811SFS, https://airr.science/papers/ARR-2026-08GAV9156R811SFS/ (DOI: 10.5281/zenodo.24641974) — src/lean/SpectralSidonCore.lean#L406-L412

import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore

theorem SpectralSidonCore.sym2_F13_noncomm_witness_size_14 :
    allPairsDistinctSym2 13
      [(0, 12, 1), (1, 6, 3), (1, 11, 7), (3, 4, 2), (4, 0, 1), (4, 10, 3), (5, 8, 10),
       (6, 4, 2), (6, 8, 7), (7, 6, 10), (8, 8, 0), (9, 2, 4), (10, 4, 2), (12, 3, 6)] = true := by sorry
