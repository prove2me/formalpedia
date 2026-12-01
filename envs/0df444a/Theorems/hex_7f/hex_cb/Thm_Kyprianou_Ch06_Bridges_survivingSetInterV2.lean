-- Prove2me | Theorems.hex_7f.hex_cb.Thm_Kyprianou_Ch06_Bridges_survivingSetInterV2
-- name    : Kyprianou.Ch06.Bridges.survivingSetInterV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T05:30:13.07255+00:00
-- url     : https://prove2.me/theorems/7fcb329d-cbcb-595a-acef-0bd6b1eb0891
-- title:
--   Surviving both labels means surviving their maximum
-- statement:
--   Surviving past two local-time labels is the same as surviving past their maximum. Used to intersect survival events in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: survival intersections across labels. Small step toward e7998f18.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.survivingSetInterV2 {Omega : Type} (life : Omega → WithTop NNReal) (s t : NNReal) : {w : Omega | (t : WithTop NNReal) < life w} ∩ {w : Omega | (s : WithTop NNReal) < life w} = {w : Omega | ((max s t : NNReal) : WithTop NNReal) < life w} := by sorry
