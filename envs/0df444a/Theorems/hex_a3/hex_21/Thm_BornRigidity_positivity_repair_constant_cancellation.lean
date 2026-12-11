-- Prove2me | Theorems.hex_a3.hex_21.Thm_BornRigidity_positivity_repair_constant_cancellation
-- name    : BornRigidity.positivity_repair_constant_cancellation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:32:35.539704+00:00
-- url     : https://prove2.me/theorems/a321b505-af43-508b-814f-4683b9950efb
-- title:
--   Positivity repair constant cancellation: Theorem 15: Exact positivity-repair constant cancellation (Theorem 3.4)
-- statement:
--   Theorem 15: Exact positivity-repair constant cancellation (Theorem 3.4).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BornRigidity.positivity_repair_constant_cancellation` from `lean/BornRigidity.lean` (`ARR-2026-0DZQ2WNKPW8GCTPA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Orthogonal Measurements Maximize All-Degree Born Rigidity among Equal-Trace Rank-One POVM Orbits in Dimension Five and Above", AIRR.SCIENCE record ARR-2026-0DZQ2WNKPW8GCTPA, https://airr.science/papers/ARR-2026-0DZQ2WNKPW8GCTPA/ — lean/BornRigidity.lean#L424-L428

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity

theorem BornRigidity.positivity_repair_constant_cancellation (d : Nat) (hd : d >= 2) :
    2 * (d - 1) * (d - 1) * (d * (d + 1)) = (d * (d + 1)) * 2 * ((d - 1) * (d - 1)) := by sorry
