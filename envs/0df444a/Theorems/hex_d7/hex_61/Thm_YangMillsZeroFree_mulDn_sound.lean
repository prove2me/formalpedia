-- Prove2me | Theorems.hex_d7.hex_61.Thm_YangMillsZeroFree_mulDn_sound
-- name    : YangMillsZeroFree.mulDn_sound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:57:25.318762+00:00
-- url     : https://prove2.me/theorems/d761504f-4b8e-5bb2-8ffc-9892c3df524d
-- title:
--   Mul Dn sound: Mechanized soundness of `mulDn`: `mulDn a b * S <= a * b`
-- statement:
--   Mechanized soundness of `mulDn`: `mulDn a b * S <= a * b`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YangMillsZeroFree.mulDn_sound` from `src/lean/ZeroFreeCerts.lean` (`ARR-2026-6B99M5B5GM89WV1B`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "One-Factorization Polymer Bounds and Sharp Complex Zero-Free Discs for d-Dimensional SU(N) Wilson Lattice Yang-Mills Theory", AIRR.SCIENCE record ARR-2026-6B99M5B5GM89WV1B, https://airr.science/papers/ARR-2026-6B99M5B5GM89WV1B/ (DOI: 10.5281/zenodo.24646459) — src/lean/ZeroFreeCerts.lean#L52-L57

import Definitions.hex_41.hex_53.Def_ZeroFreeCerts_89WV1B

set_option maxRecDepth 8192
open YangMillsZeroFree

theorem YangMillsZeroFree.mulDn_sound (a b : Nat) : mulDn a b * S ≤ a * b := by sorry
