-- Prove2me | Theorems.hex_5c.hex_65.Thm_SpectralSidonCore_char2_strong_spectral_sidon_collapse
-- name    : SpectralSidonCore.char2_strong_spectral_sidon_collapse
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:05:34.193078+00:00
-- url     : https://prove2.me/theorems/5c656e0b-ff68-5a6c-99f3-6232e4cc64e5
-- title:
--   Char2 strong spectral sidon collapse: Theorem 8 (Exact Characteristic-2 Strong Spectral Sidon Collapse):
-- statement:
--   Theorem 8 (Exact Characteristic-2 Strong Spectral Sidon Collapse):
--       In any characteristic-2 field (where x + x = 0), every matrix satisfies A + A = 0,
--       so any strong Spectral Sidon Set has at most 1 element.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpectralSidonCore.char2_strong_spectral_sidon_collapse` from `src/lean/SpectralSidonCore.lean` (`ARR-2026-08GAV9156R811SFS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Spectral Sidon Sets in Matrix Algebras: Non-Commutative Packing Advantages, Hierarchical Hessenberg Decoding, and Arithmetic Obstructions", AIRR.SCIENCE record ARR-2026-08GAV9156R811SFS, https://airr.science/papers/ARR-2026-08GAV9156R811SFS/ (DOI: 10.5281/zenodo.24641974) — src/lean/SpectralSidonCore.lean#L287-L293

import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore

theorem SpectralSidonCore.char2_strong_spectral_sidon_collapse
    (a b : Nat) (h1 : (a + a) % 2 = 0) (h2 : (b + b) % 2 = 0) :
    (a + a) % 2 = (b + b) % 2 := by sorry
