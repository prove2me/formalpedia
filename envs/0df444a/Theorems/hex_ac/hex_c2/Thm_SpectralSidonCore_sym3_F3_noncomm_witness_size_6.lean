-- Prove2me | Theorems.hex_ac.hex_c2.Thm_SpectralSidonCore_sym3_F3_noncomm_witness_size_6
-- name    : SpectralSidonCore.sym3_F3_noncomm_witness_size_6
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:06:27.319034+00:00
-- url     : https://prove2.me/theorems/acc21724-e6c4-5bfa-8fa2-5230adb48019
-- title:
--   Sym3 F3 noncomm witness size 6: Theorem 15 (Exact Non-Commutative Witness in Sym_3(F_3), Size 6 > 4 = Split/Elliptic Ceiling):
-- statement:
--   Theorem 15 (Exact Non-Commutative Witness in Sym_3(F_3), Size 6 > 4 = Split/Elliptic Ceiling):
--       Saturates the absolute counting ceiling 6 (21 distinct charpolys out of 27), strictly exceeding
--       both the split-torus and elliptic-torus ceilings (4) by 50%.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpectralSidonCore.sym3_F3_noncomm_witness_size_6` from `src/lean/SpectralSidonCore.lean` (`ARR-2026-08GAV9156R811SFS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Spectral Sidon Sets in Matrix Algebras: Non-Commutative Packing Advantages, Hierarchical Hessenberg Decoding, and Arithmetic Obstructions", AIRR.SCIENCE record ARR-2026-08GAV9156R811SFS, https://airr.science/papers/ARR-2026-08GAV9156R811SFS/ (DOI: 10.5281/zenodo.24641974) — src/lean/SpectralSidonCore.lean#L437-L444

import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore

theorem SpectralSidonCore.sym3_F3_noncomm_witness_size_6 :
    allPairsDistinctSym3 3
      [[0, 0, 0, 2, 2, 1], [0, 0, 1, 0, 0, 0], [0, 2, 1, 0, 0, 2],
       [1, 0, 0, 2, 0, 2], [2, 2, 0, 0, 0, 0], [2, 2, 0, 0, 1, 2]] = true := by sorry
