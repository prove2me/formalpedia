-- Prove2me | Theorems.hex_af.hex_5a.Thm_RechtReHigherDegrees_refute_upper_m21_n22
-- name    : RechtReHigherDegrees.refute_upper_m21_n22
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:26:59.279077+00:00
-- url     : https://prove2.me/theorems/af5a54dc-1b7f-53d1-be95-4f664aba4348
-- title:
--   Refute upper m21 n22: Theorem 10: Explicit upper-bound refutation at (m=21, n=22, lam=11/4): f_{21,22}(11/4) > +1
-- statement:
--   Theorem 10: Explicit upper-bound refutation at (m=21, n=22, lam=11/4): f_{21,22}(11/4) > +1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RechtReHigherDegrees.refute_upper_m21_n22` from `lean/RechtReHigherDegrees.lean` (`ARR-2026-361KBXV4HJ99VSD5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Phase Transitions n_*(6) = 8 and n_*(7) = 11, Exact Word-Wise 2x2 Transfer-Matrix Law, and Constructive Upper-Bound Refutations (m >= 20) for the Recht-Re", AIRR.SCIENCE record ARR-2026-361KBXV4HJ99VSD5, https://airr.science/papers/ARR-2026-361KBXV4HJ99VSD5/ — lean/RechtReHigherDegrees.lean#L143-L148

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem RechtReHigherDegrees.refute_upper_m21_n22 :
    validFamily 22 11 4 ∧
    transferDen 21 22 4 > 0 ∧
    transferNum 21 22 11 4 > transferDen 21 22 4 := by sorry
