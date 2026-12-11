-- Prove2me | Theorems.hex_be.hex_4e.Thm_BornRigidity_choose_absorb
-- name    : BornRigidity.choose_absorb
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:30:56.012819+00:00
-- url     : https://prove2.me/theorems/be4eabc6-98ee-5831-917e-bf9686a7ac71
-- title:
--   Choose absorb: Helper: Pascal absorption identity (k + 1) * C(n + 1, k + 1) = (n + 1) * C(n, k)
-- statement:
--   Helper: Pascal absorption identity (k + 1) * C(n + 1, k + 1) = (n + 1) * C(n, k).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BornRigidity.choose_absorb` from `lean/BornRigidity.lean` (`ARR-2026-0DZQ2WNKPW8GCTPA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Orthogonal Measurements Maximize All-Degree Born Rigidity among Equal-Trace Rank-One POVM Orbits in Dimension Five and Above", AIRR.SCIENCE record ARR-2026-0DZQ2WNKPW8GCTPA, https://airr.science/papers/ARR-2026-0DZQ2WNKPW8GCTPA/ — lean/BornRigidity.lean#L73-L101

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity

theorem BornRigidity.choose_absorb : ∀ (n k : Nat), (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by sorry
