-- Prove2me | Theorems.hex_a1.hex_11.Thm_BornRigidity_choose_diag_mono
-- name    : BornRigidity.choose_diag_mono
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:32:47.819512+00:00
-- url     : https://prove2.me/theorems/a111970f-9a12-568f-a9ec-b2859c12d6bb
-- title:
--   Choose diag mono: Helper: C(d + k - 2, k) <= C(d + k - 1, k + 1) for all d >= 2, k >= 0
-- statement:
--   Helper: C(d + k - 2, k) <= C(d + k - 1, k + 1) for all d >= 2, k >= 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BornRigidity.choose_diag_mono` from `lean/BornRigidity.lean` (`ARR-2026-0DZQ2WNKPW8GCTPA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Orthogonal Measurements Maximize All-Degree Born Rigidity among Equal-Trace Rank-One POVM Orbits in Dimension Five and Above", AIRR.SCIENCE record ARR-2026-0DZQ2WNKPW8GCTPA, https://airr.science/papers/ARR-2026-0DZQ2WNKPW8GCTPA/ — lean/BornRigidity.lean#L103-L112

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity

theorem BornRigidity.choose_diag_mono (d k : Nat) (hd : d >= 2) :
    choose (d + k - 2) k <= choose (d + k - 1) (k + 1) := by sorry
