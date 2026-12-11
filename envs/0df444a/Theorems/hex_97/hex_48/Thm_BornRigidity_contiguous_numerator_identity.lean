-- Prove2me | Theorems.hex_97.hex_48.Thm_BornRigidity_contiguous_numerator_identity
-- name    : BornRigidity.contiguous_numerator_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:30:45.098847+00:00
-- url     : https://prove2.me/theorems/974891c3-4398-58d5-a817-0ea575a40d9c
-- title:
--   Contiguous numerator identity: Theorem 1: Exact algebraic numerator identity powering Lemma 4.1's
-- statement:
--   Theorem 1: Exact algebraic numerator identity powering Lemma 4.1's
--       contiguous Jacobi recurrence:
--         (k - r + 1)(k + d - 2) - (k + 1)(k + d + r - 2) = -r(2k + d - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BornRigidity.contiguous_numerator_identity` from `lean/BornRigidity.lean` (`ARR-2026-0DZQ2WNKPW8GCTPA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Orthogonal Measurements Maximize All-Degree Born Rigidity among Equal-Trace Rank-One POVM Orbits in Dimension Five and Above", AIRR.SCIENCE record ARR-2026-0DZQ2WNKPW8GCTPA, https://airr.science/papers/ARR-2026-0DZQ2WNKPW8GCTPA/ — lean/BornRigidity.lean#L50-L71

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity

theorem BornRigidity.contiguous_numerator_identity (k d r : Int) :
    (k - r + 1) * (k + d - 2) - (k + 1) * (k + d + r - 2) = -(r * (2 * k + d - 1)) := by sorry
