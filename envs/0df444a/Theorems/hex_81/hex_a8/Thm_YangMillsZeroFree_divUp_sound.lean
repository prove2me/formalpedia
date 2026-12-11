-- Prove2me | Theorems.hex_81.hex_a8.Thm_YangMillsZeroFree_divUp_sound
-- name    : YangMillsZeroFree.divUp_sound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:57:13.545919+00:00
-- url     : https://prove2.me/theorems/81a8cff7-10b6-50db-9599-2f4bfc102aa3
-- title:
--   Div Up sound: Mechanized soundness of `divUp`: `a * S <= divUp a b * b` whenever `b > 0`
-- statement:
--   Mechanized soundness of `divUp`: `a * S <= divUp a b * b` whenever `b > 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YangMillsZeroFree.divUp_sound` from `src/lean/ZeroFreeCerts.lean` (`ARR-2026-6B99M5B5GM89WV1B`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "One-Factorization Polymer Bounds and Sharp Complex Zero-Free Discs for d-Dimensional SU(N) Wilson Lattice Yang-Mills Theory", AIRR.SCIENCE record ARR-2026-6B99M5B5GM89WV1B, https://airr.science/papers/ARR-2026-6B99M5B5GM89WV1B/ (DOI: 10.5281/zenodo.24646459) — src/lean/ZeroFreeCerts.lean#L44-L50

import Definitions.hex_41.hex_53.Def_ZeroFreeCerts_89WV1B

set_option maxRecDepth 8192
open YangMillsZeroFree

theorem YangMillsZeroFree.divUp_sound (a b : Nat) (hb : 0 < b) : a * S ≤ divUp a b * b := by sorry
