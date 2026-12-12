-- Prove2me | Theorems.hex_c2.hex_8f.Thm_HardyCarlemanHilbertOpial_sumPairs_nonneg
-- name    : HardyCarlemanHilbertOpial.sumPairs_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T10:52:05.932359+00:00
-- url     : https://prove2.me/theorems/c28ff575-01c4-5881-8ce3-c3b4d38d1614
-- title:
--   Sum Pairs nonneg (ARR-2026-6MNXQW8YX096Q98H)
-- statement:
--   Formalized theorem `HardyCarlemanHilbertOpial.sumPairs_nonneg` from **Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Midpoint Spectral Envelopes, and Sharp Even/Odd Two-Endpoint Discrete Opial Inequalities** (`ARR-2026-6MNXQW8YX096Q98H`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HardyCarlemanHilbertOpial.lean` (`ARR-2026-6MNXQW8YX096Q98H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Mid", AIRR.SCIENCE record ARR-2026-6MNXQW8YX096Q98H, https://airr.science/papers/ARR-2026-6MNXQW8YX096Q98H/ — src/lean/HardyCarlemanHilbertOpial.lean#L97-L106

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem HardyCarlemanHilbertOpial.sumPairs_nonneg {g : Nat → Nat → Int}
    (hg : ∀ i j, 1 ≤ i → i < j → 0 ≤ g i j) : ∀ n : Nat, 0 ≤ sumPairs g n := by sorry
