-- Prove2me | Theorems.hex_bb.hex_a0.Thm_SpectralSidonCore_sym2_F5_noncomm_witness_size_6
-- name    : SpectralSidonCore.sym2_F5_noncomm_witness_size_6
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:06:03.86275+00:00
-- url     : https://prove2.me/theorems/bba06a5a-6c84-569b-8fa2-47171741ddb4
-- title:
--   Sym2 F5 noncomm witness size 6: Theorem 11 (Exact Non-Commutative Witness in Sym_2(F_5), Size 6 > 5 = Commuting Ceiling):
-- statement:
--   Theorem 11 (Exact Non-Commutative Witness in Sym_2(F_5), Size 6 > 5 = Commuting Ceiling):
--       Saturates the absolute counting ceiling 6 (21 distinct charpolys out of 25).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpectralSidonCore.sym2_F5_noncomm_witness_size_6` from `src/lean/SpectralSidonCore.lean` (`ARR-2026-08GAV9156R811SFS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Spectral Sidon Sets in Matrix Algebras: Non-Commutative Packing Advantages, Hierarchical Hessenberg Decoding, and Arithmetic Obstructions", AIRR.SCIENCE record ARR-2026-08GAV9156R811SFS, https://airr.science/papers/ARR-2026-08GAV9156R811SFS/ (DOI: 10.5281/zenodo.24641974) — src/lean/SpectralSidonCore.lean#L384-L389

import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore

theorem SpectralSidonCore.sym2_F5_noncomm_witness_size_6 :
    allPairsDistinctSym2 5
      [(0, 1, 1), (0, 3, 0), (1, 2, 1), (2, 0, 0), (3, 2, 4), (4, 1, 4)] = true := by sorry
