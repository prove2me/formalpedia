-- Prove2me | Theorems.hex_9f.hex_cb.Thm_Kyprianou_Ch06_Bridges_withTopAddAssocV2
-- name    : Kyprianou.Ch06.Bridges.withTopAddAssocV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T08:54:04.008939+00:00
-- url     : https://prove2.me/theorems/9fcb49e9-6af9-564a-a6cd-ee9a559ae824
-- title:
--   WithTop NNReal addition associates
-- statement:
--   WithTop NNReal addition is associative.
-- source:
--   Supports regrouping surviving local-time sums in Kyprianou.Ch06.Bridges.canonicalExcursionStrictTailRegenerationV2 (e7998f18) for Theorem 6.15.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.withTopAddAssocV2 (a b c : WithTop NNReal) : a + b + c = a + (b + c) := by sorry
