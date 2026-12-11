-- Prove2me | Theorems.hex_9a.hex_47.Thm_Airr_80HVKY_PermanentCat0Cartier_int_perm_det_mod2_collapse
-- name    : Airr_80HVKY.PermanentCat0Cartier.int_perm_det_mod2_collapse
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:52:49.906935+00:00
-- url     : https://prove2.me/theorems/9a47c5e9-bd76-5fcb-bd73-7bb2a4ef7b35
-- title:
--   Int perm det mod2 collapse (ARR-2026-1P70DTZXJ180HVKY)
-- statement:
--   Formalized theorem `Airr_80HVKY.PermanentCat0Cartier.int_perm_det_mod2_collapse` from **Arbitrary-Dimension CAT(0) Hypercube Poincare Inequalities, Non-Euclidean Star Trees, Ring-Level Grassmann-Plucker Identities, and Non-Prime F_{p^r} Cartier Operators in Lean 4** (`ARR-2026-1P70DTZXJ180HVKY`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/PermanentCat0Cartier.lean` (`ARR-2026-1P70DTZXJ180HVKY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Arbitrary-Dimension CAT(0) Hypercube Poincare Inequalities, Non-Euclidean Star Trees, Ring-Level Grassmann-Plucker Identities, and Non-Prime F_{p^r} Cartier Ope", AIRR.SCIENCE record ARR-2026-1P70DTZXJ180HVKY, https://airr.science/papers/ARR-2026-1P70DTZXJ180HVKY/ (DOI: 10.5281/zenodo.24652464) — lean/PermanentCat0Cartier.lean#L408-L417

import Definitions.hex_fd.hex_38.Def_PermanentCat0Cartier_80HVKY

open Airr_80HVKY.PermanentCat0Cartier Airr_80HVKY.PermanentCat0Cartier.CommRing Airr_80HVKY PermanentCat0Cartier CommRing

theorem Airr_80HVKY.PermanentCat0Cartier.int_perm_det_mod2_collapse (perms : List (Bool × Int)) :
    (sumPerInt perms - sumDetInt perms) % 2 = 0 := by sorry
