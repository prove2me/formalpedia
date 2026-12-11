-- Prove2me | Theorems.hex_76.hex_8e.Thm_BornRigidity_harmonic_dimension_identity
-- name    : BornRigidity.harmonic_dimension_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:32:53.691513+00:00
-- url     : https://prove2.me/theorems/768e8be6-4d13-58ac-b482-6ae7b49b632e
-- title:
--   Harmonic dimension identity: Theorem 3: Exact harmonic dimension identity for all d >= 2, k >= 1:
-- statement:
--   Theorem 3: Exact harmonic dimension identity for all d >= 2, k >= 1:
--       (d - 1)^2 * (C(d+k-1, k)^2 - C(d+k-2, k-1)^2)
--       = (d - 1) * (d + 2k - 1) * C(d+k-2, k)^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BornRigidity.harmonic_dimension_identity` from `lean/BornRigidity.lean` (`ARR-2026-0DZQ2WNKPW8GCTPA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Orthogonal Measurements Maximize All-Degree Born Rigidity among Equal-Trace Rank-One POVM Orbits in Dimension Five and Above", AIRR.SCIENCE record ARR-2026-0DZQ2WNKPW8GCTPA, https://airr.science/papers/ARR-2026-0DZQ2WNKPW8GCTPA/ — lean/BornRigidity.lean#L136-L210

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity

theorem BornRigidity.harmonic_dimension_identity (d k : Nat) (hd : d >= 2) (hk : k >= 1) :
    let a := choose (d + k - 1) k
    let b := choose (d + k - 2) (k - 1)
    let c := choose (d + k - 2) k
    (d - 1) * (d - 1) * (a * a - b * b) = (d - 1) * (d + 2 * k - 1) * (c * c) := by sorry
