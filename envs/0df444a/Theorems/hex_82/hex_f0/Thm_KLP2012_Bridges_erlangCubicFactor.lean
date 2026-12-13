-- Prove2me | Theorems.hex_82.hex_f0.Thm_KLP2012_Bridges_erlangCubicFactor
-- name    : KLP2012.Bridges.erlangCubicFactor
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:42:52.789139+00:00
-- url     : https://prove2.me/theorems/82f0e5d7-d49c-51fd-bf91-61b834a00261
-- title:
--   Erlang-2 scaling cubic factors at its three real roots
-- statement:
--   The three distinct roots identify the cubic with its exact leading coefficient and three linear factors.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), Erlang example.

import Mathlib
open MeasureTheory Set Filter
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.erlangCubicFactor (c a b p x : ℝ)
    (hab : a≠b) (hap : a≠p) (hbp : b≠p)
    (ha : (c*a-101/10)*(1+a)^2+10=0)
    (hb : (c*b-101/10)*(1+b)^2+10=0)
    (hp : (c*p-101/10)*(1+p)^2+10=0) :
    (c*x-101/10)*(1+x)^2+10 = c*(x-a)*(x-b)*(x-p) := by sorry
