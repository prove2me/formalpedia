-- Prove2me | Theorems.hex_61.hex_7f.Thm_SpectralSidonCore_sym2_F7_noncomm_witness_size_8
-- name    : SpectralSidonCore.sym2_F7_noncomm_witness_size_8
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:06:09.697481+00:00
-- url     : https://prove2.me/theorems/617f9b1b-7679-51b2-86e1-d001e7ddf021
-- title:
--   Sym2 F7 noncomm witness size 8: Theorem 12 (Exact Non-Commutative Witness in Sym_2(F_7), Size 8 > 7 = Commuting Ceiling):
-- statement:
--   Theorem 12 (Exact Non-Commutative Witness in Sym_2(F_7), Size 8 > 7 = Commuting Ceiling):
--       Achieves 36 distinct charpolys out of 49, strictly surpassing every commuting family in M_2(F_7).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpectralSidonCore.sym2_F7_noncomm_witness_size_8` from `src/lean/SpectralSidonCore.lean` (`ARR-2026-08GAV9156R811SFS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Spectral Sidon Sets in Matrix Algebras: Non-Commutative Packing Advantages, Hierarchical Hessenberg Decoding, and Arithmetic Obstructions", AIRR.SCIENCE record ARR-2026-08GAV9156R811SFS, https://airr.science/papers/ARR-2026-08GAV9156R811SFS/ (DOI: 10.5281/zenodo.24641974) — src/lean/SpectralSidonCore.lean#L391-L396

import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore

theorem SpectralSidonCore.sym2_F7_noncomm_witness_size_8 :
    allPairsDistinctSym2 7
      [(0, 4, 1), (2, 3, 2), (3, 0, 5), (3, 2, 4), (4, 4, 0), (4, 5, 0), (5, 0, 2), (6, 0, 4)] = true := by sorry
