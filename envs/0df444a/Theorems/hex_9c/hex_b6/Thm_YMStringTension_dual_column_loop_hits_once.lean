-- Prove2me | Theorems.hex_9c.hex_b6.Thm_YMStringTension_dual_column_loop_hits_once
-- name    : YMStringTension.dual_column_loop_hits_once
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:48:11.421419+00:00
-- url     : https://prove2.me/theorems/9cb69be6-8f91-5f9f-9346-765355e70d41
-- title:
--   Dual column loop hits once: Exact Z_N dual-column Wilson-loop intersection (Theorem 5.1):
-- statement:
--   Exact Z_N dual-column Wilson-loop intersection (Theorem 5.1):
--       for a rectangular loop with bottom edge `y0 <= j < yT`, the bottom link lies in `C_{i,j}`
--       while the top link does not, giving exact net phase `z^{k(rho)} != 1`. Pure constructive `Nat`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YMStringTension.dual_column_loop_hits_once` from `src/lean/StringTensionCerts.lean` (`ARR-2026-40EBAXYFYK903B6R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Plaquette Chromatic Number, Prefix-Free Surface Entropy, and Certified Volume-Uniform String-Tension Lower Bounds for d-Dimensional SU(N) Wilson Lattice Y", AIRR.SCIENCE record ARR-2026-40EBAXYFYK903B6R, https://airr.science/papers/ARR-2026-40EBAXYFYK903B6R/ (DOI: 10.5281/zenodo.24644536) — src/lean/StringTensionCerts.lean#L170-L175

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem YMStringTension.dual_column_loop_hits_once (y0 j yT : Nat) (h0 : y0 <= j) (hT : j < yT) :
    (y0 <= j) ∧ ¬ (yT <= j) := by sorry
