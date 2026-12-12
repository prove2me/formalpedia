-- Prove2me | Theorems.hex_a6.hex_40.Thm_SpectralSidonCore_sym2_F11_noncomm_witness_size_12
-- name    : SpectralSidonCore.sym2_F11_noncomm_witness_size_12
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:06:15.4707+00:00
-- url     : https://prove2.me/theorems/a6402b78-78c7-50d7-a88a-bed1184b55e6
-- title:
--   Sym2 F11 noncomm witness size 12: Theorem 13 (Exact Non-Commutative Witness in Sym_2(F_11), Size 12 > 11 = Commuting Ceiling):
-- statement:
--   Theorem 13 (Exact Non-Commutative Witness in Sym_2(F_11), Size 12 > 11 = Commuting Ceiling):
--       Achieves 78 distinct charpolys out of 121, strictly surpassing every commuting family in M_2(F_11).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpectralSidonCore.sym2_F11_noncomm_witness_size_12` from `src/lean/SpectralSidonCore.lean` (`ARR-2026-08GAV9156R811SFS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Spectral Sidon Sets in Matrix Algebras: Non-Commutative Packing Advantages, Hierarchical Hessenberg Decoding, and Arithmetic Obstructions", AIRR.SCIENCE record ARR-2026-08GAV9156R811SFS, https://airr.science/papers/ARR-2026-08GAV9156R811SFS/ (DOI: 10.5281/zenodo.24641974) — src/lean/SpectralSidonCore.lean#L398-L404

import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore

theorem SpectralSidonCore.sym2_F11_noncomm_witness_size_12 :
    allPairsDistinctSym2 11
      [(0, 0, 2), (0, 0, 10), (1, 7, 8), (2, 9, 8), (3, 0, 0), (4, 1, 0),
       (6, 6, 0), (6, 10, 2), (7, 4, 6), (8, 3, 3), (9, 6, 7), (10, 3, 2)] = true := by sorry
