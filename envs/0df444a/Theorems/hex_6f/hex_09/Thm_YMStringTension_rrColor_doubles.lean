-- Prove2me | Theorems.hex_6f.hex_09.Thm_YMStringTension_rrColor_doubles
-- name    : YMStringTension.rrColor_doubles
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:50:28.386408+00:00
-- url     : https://prove2.me/theorems/6f0996f5-3e88-5d6f-ad8f-036ebb9ef6d7
-- title:
--   Rr Color doubles: Exact round-robin recovery: for every `d >= 2` and `a, b < 2d - 1`,
-- statement:
--   Exact round-robin recovery: for every `d >= 2` and `a, b < 2d - 1`,
--       the color `c = (d * (a + b)) % (2d - 1)` satisfies `(2 * c) % (2d - 1) = (a + b) % (2d - 1)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YMStringTension.rrColor_doubles` from `src/lean/StringTensionCerts.lean` (`ARR-2026-40EBAXYFYK903B6R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Plaquette Chromatic Number, Prefix-Free Surface Entropy, and Certified Volume-Uniform String-Tension Lower Bounds for d-Dimensional SU(N) Wilson Lattice Y", AIRR.SCIENCE record ARR-2026-40EBAXYFYK903B6R, https://airr.science/papers/ARR-2026-40EBAXYFYK903B6R/ (DOI: 10.5281/zenodo.24644536) — src/lean/StringTensionCerts.lean#L35-L46

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem YMStringTension.rrColor_doubles (d a b : Nat) (hd : d >= 2) :
    (2 * ((d * (a + b)) % (2 * d - 1))) % (2 * d - 1) = (a + b) % (2 * d - 1) := by sorry
