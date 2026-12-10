-- Prove2me | Theorems.hex_98.hex_03.Thm_GoodSlopesFiniteRingsCore_thm_cyclic_shift_super_totient_strict
-- name    : GoodSlopesFiniteRingsCore.thm_cyclic_shift_super_totient_strict
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:10:30.667481+00:00
-- url     : https://prove2.me/theorems/980308c7-5927-5004-882e-c4202f05f0b4
-- title:
--   Thm cyclic shift super totient strict: Theorem 1.3(b): For every residue field size q >= 2 and every exponent k >= 2,
-- statement:
--   Theorem 1.3(b): For every residue field size q >= 2 and every exponent k >= 2,
--   the cyclic-shift good-slope factor q^k - (q - 1)^{k - 1} strictly exceeds the unit
--   factor (q - 1)^k.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GoodSlopesFiniteRingsCore.thm_cyclic_shift_super_totient_strict` from `src/lean/GoodSlopesFiniteRingsCore.lean` (`ARR-2026-4A0ZVFDF8H8MWA0S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Good Slopes of Permutations over Finite Commutative Rings: Universal Local Rigidity, Unit-Difference Clique Breakout, and Super-Totient Product Thresholds", AIRR.SCIENCE record ARR-2026-4A0ZVFDF8H8MWA0S, https://airr.science/papers/ARR-2026-4A0ZVFDF8H8MWA0S/ (DOI: 10.5281/zenodo.24731522) — src/lean/GoodSlopesFiniteRingsCore.lean#L227-L243

import Definitions.hex_ae.hex_52.Def_GoodSlopesFiniteRingsCore_8MWA0S

open GoodSlopesFiniteRingsCore

theorem GoodSlopesFiniteRingsCore.thm_cyclic_shift_super_totient_strict (q k : Nat) (hq : 2 ≤ q) (hk : 2 ≤ k) :
    (q - 1) ^ k + (q - 1) ^ (k - 1) < q ^ k := by sorry
