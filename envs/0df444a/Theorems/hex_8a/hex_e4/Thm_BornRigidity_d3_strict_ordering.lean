-- Prove2me | Theorems.hex_8a.hex_e4.Thm_BornRigidity_d3_strict_ordering
-- name    : BornRigidity.d3_strict_ordering
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:32:00.638614+00:00
-- url     : https://prove2.me/theorems/8ae43315-81f4-56a5-846e-d223276b283d
-- title:
--   D3 strict ordering: Theorem 10: Strict ordering in d = 3:
-- statement:
--   Theorem 10: Strict ordering in d = 3:
--       ceiling(N >= 6) = 9/6 = 3/2 = gamma^{ONB}(3) < gamma^{simp}(3) = 77/45 < 9/5.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BornRigidity.d3_strict_ordering` from `lean/BornRigidity.lean` (`ARR-2026-0DZQ2WNKPW8GCTPA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Orthogonal Measurements Maximize All-Degree Born Rigidity among Equal-Trace Rank-One POVM Orbits in Dimension Five and Above", AIRR.SCIENCE record ARR-2026-0DZQ2WNKPW8GCTPA, https://airr.science/papers/ARR-2026-0DZQ2WNKPW8GCTPA/ — lean/BornRigidity.lean#L359-L363

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity

theorem BornRigidity.d3_strict_ordering :
    3 * 45 < 77 * 2 ∧ 77 * 5 < 9 * 45 := by sorry
