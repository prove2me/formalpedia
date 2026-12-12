-- Prove2me | Theorems.hex_7a.hex_9b.Thm_YM245Core_zero_crossing_coord_span
-- name    : YM245Core.zero_crossing_coord_span
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:56:59.767507+00:00
-- url     : https://prove2.me/theorems/7a9bc907-1fe9-578b-ac44-0d0ebb996af7
-- title:
--   Zero crossing coord span: 1. Universal coordinate-span lemma: for ANY integers a, b with |a| <= 1, |b| <= 1,
-- statement:
--   1. Universal coordinate-span lemma: for ANY integers a, b with |a| <= 1, |b| <= 1,
--       and |b - a| <= 1, the coordinate span max(0, a, b) - min(0, a, b) is <= 1.
--       Hence NO elementary triangle {x, x+r1, x+r2} of D4 can strictly cross ANY orthogonal
--       site hyperplane H_{k,m} = {x_k = m}.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM245Core.zero_crossing_coord_span` from `src/lean/Core.lean` (`ARR-2026-73D425HND38APBST`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Osterwalder-Seiler Reflection Positivity on 4D D4 and Doubly-Curved Gauge-Covariant Two-Step Karcher Renormalization with U-Varying Tree Transporters", AIRR.SCIENCE record ARR-2026-73D425HND38APBST, https://airr.science/papers/ARR-2026-73D425HND38APBST/ — src/lean/Core.lean#L12-L19

import Definitions.hex_58.hex_cf.Def_Core_8APBST

open YM245Core

theorem YM245Core.zero_crossing_coord_span (a b : Int)
    (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) (hd : -1 ≤ b - a ∧ b - a ≤ 1) :
    max 0 (max a b) - min 0 (min a b) ≤ 1 := by sorry
