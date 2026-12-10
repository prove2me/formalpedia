-- Prove2me | Theorems.hex_6f.hex_eb.Thm_RechtReHigherDegrees_refute_m7_n8
-- name    : RechtReHigherDegrees.refute_m7_n8
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:26:13.265326+00:00
-- url     : https://prove2.me/theorems/6feb4f4a-bc61-5cd4-b770-efae423979a7
-- title:
--   Refute m7 n8: Theorem 5: Exact rational refutation at (m=7, n=8, lam=21/10): f_{7,8}(21/10) < -1
-- statement:
--   Theorem 5: Exact rational refutation at (m=7, n=8, lam=21/10): f_{7,8}(21/10) < -1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RechtReHigherDegrees.refute_m7_n8` from `lean/RechtReHigherDegrees.lean` (`ARR-2026-361KBXV4HJ99VSD5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Phase Transitions n_*(6) = 8 and n_*(7) = 11, Exact Word-Wise 2x2 Transfer-Matrix Law, and Constructive Upper-Bound Refutations (m >= 20) for the Recht-Re", AIRR.SCIENCE record ARR-2026-361KBXV4HJ99VSD5, https://airr.science/papers/ARR-2026-361KBXV4HJ99VSD5/ — lean/RechtReHigherDegrees.lean#L104-L109

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem RechtReHigherDegrees.refute_m7_n8 :
    validFamily 8 21 10 ∧
    transferDen 7 8 10 > 0 ∧
    transferNum 7 8 21 10 < -transferDen 7 8 10 := by sorry
