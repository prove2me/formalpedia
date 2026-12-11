-- Prove2me | Theorems.hex_6f.hex_72.Thm_YMStringTension_same_axis_gets_color_zero
-- name    : YMStringTension.same_axis_gets_color_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:47:10.442835+00:00
-- url     : https://prove2.me/theorems/6f72335a-a6c2-5582-af2c-4dea45365470
-- title:
--   Same axis gets color zero: Universal proof that the forbidden 0-th matching `F_0` consists of all same-axis pairs:
-- statement:
--   Universal proof that the forbidden 0-th matching `F_0` consists of all same-axis pairs:
--       for every `d >= 2` and every axis `mu < d`, `rrColor d (nodeToLabel d mu 0) (nodeToLabel d mu 1) = 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YMStringTension.same_axis_gets_color_zero` from `src/lean/StringTensionCerts.lean` (`ARR-2026-40EBAXYFYK903B6R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Plaquette Chromatic Number, Prefix-Free Surface Entropy, and Certified Volume-Uniform String-Tension Lower Bounds for d-Dimensional SU(N) Wilson Lattice Y", AIRR.SCIENCE record ARR-2026-40EBAXYFYK903B6R, https://airr.science/papers/ARR-2026-40EBAXYFYK903B6R/ (DOI: 10.5281/zenodo.24644536) — src/lean/StringTensionCerts.lean#L82-L93

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem YMStringTension.same_axis_gets_color_zero (d mu : Nat) (hd : d >= 2) (hmu : mu < d) :
    rrColor d (nodeToLabel d mu 0) (nodeToLabel d mu 1) = 0 := by sorry
