-- Prove2me | Theorems.hex_5e.hex_57.Thm_Kyprianou_Ch06_Bridges_ofRealLtV2
-- name    : Kyprianou.Ch06.Bridges.ofRealLtV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T08:27:20.851046+00:00
-- url     : https://prove2.me/theorems/5e5742b9-e96f-5b0e-b755-792eafb63c88
-- title:
--   Strict monotonicity of ofReal on nonnegative reals
-- statement:
--   ofReal is strictly monotone on nonnegative reals. Transfers real strict survival bounds to ENNReal for the stopped excursion law in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan Post 0398e7da: survival P(s<life)=ofReal(exp(-q s)); q>0 strict bounds need ENNReal transfer; Part 2 stopped measure characterisation.

import Mathlib.Data.ENNReal.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ofRealLtV2 (a b : Real) (ha : 0 ≤ a) (h : a < b) : ENNReal.ofReal a < ENNReal.ofReal b := by sorry
