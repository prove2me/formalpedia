-- Prove2me | Theorems.hex_4b.hex_f9.Thm_KLP2012_Bridges_erlangPartialFraction
-- name    : KLP2012.Bridges.erlangPartialFraction
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:14:15.347581+00:00
-- url     : https://prove2.me/theorems/4bf9580c-b1e1-5fc0-ab20-e90819e55cda
-- title:
--   Exact Erlang-2 rational scale partial fractions
-- statement:
--   Factor the cubic using its three distinct zeros, checked by quadratic interpolation. Then clear the rational denominators.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
noncomputable section
set_option autoImplicit false

private def P (c t : ℝ) := (c*t-101/10)*(1+t)^2+10

theorem KLP2012.Bridges.erlangPartialFraction (c a b p x : ℝ) (hc : c≠0)
    (hab : a≠b) (hap : a≠p) (hbp : b≠p)
    (ha : (c*a-101/10)*(1+a)^2+10=0)
    (hb : (c*b-101/10)*(1+b)^2+10=0)
    (hp : (c*p-101/10)*(1+p)^2+10=0)
    (hxa : x≠a) (hxb : x≠b) (hxp : x≠p) (hx : 1+x≠0) :
    ((1+a)^2/(c*(a-b)*(a-p)))/(x-a)+
        ((1+b)^2/(c*(b-a)*(b-p)))/(x-b)+
        ((1+p)^2/(c*(p-a)*(p-b)))/(x-p) =
      (c*x-10*(1-((1+x)⁻¹)^2)-1/10)⁻¹  := by sorry
