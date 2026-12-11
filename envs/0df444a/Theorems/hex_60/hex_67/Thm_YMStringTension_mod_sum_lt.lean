-- Prove2me | Theorems.hex_60.hex_67.Thm_YMStringTension_mod_sum_lt
-- name    : YMStringTension.mod_sum_lt
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:46:57.86145+00:00
-- url     : https://prove2.me/theorems/6067f980-8df3-577d-a0e8-93c96777c623
-- title:
--   Mod sum lt: Constructive modular reduction for a sum of two residues `< m`
-- statement:
--   Constructive modular reduction for a sum of two residues `< m`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YMStringTension.mod_sum_lt` from `src/lean/StringTensionCerts.lean` (`ARR-2026-40EBAXYFYK903B6R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Plaquette Chromatic Number, Prefix-Free Surface Entropy, and Certified Volume-Uniform String-Tension Lower Bounds for d-Dimensional SU(N) Wilson Lattice Y", AIRR.SCIENCE record ARR-2026-40EBAXYFYK903B6R, https://airr.science/papers/ARR-2026-40EBAXYFYK903B6R/ (DOI: 10.5281/zenodo.24644536) — src/lean/StringTensionCerts.lean#L48-L58

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem YMStringTension.mod_sum_lt (m x y : Nat) (hx : x < m) (hy : y < m) :
    (x + y) % m = if x + y < m then x + y else x + y - m := by sorry
