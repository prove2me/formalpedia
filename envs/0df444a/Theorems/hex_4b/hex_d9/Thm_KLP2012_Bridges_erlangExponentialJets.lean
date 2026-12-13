-- Prove2me | Theorems.hex_4b.hex_d9.Thm_KLP2012_Bridges_erlangExponentialJets
-- name    : KLP2012.Bridges.erlangExponentialJets
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:29:50.96235+00:00
-- url     : https://prove2.me/theorems/4bd98bb2-cefa-5ae7-b109-e644b59a78fc
-- title:
--   Differentiate the three exponential modes at positive reserves
-- statement:
--   An exact exponential profile on the positive domain gives the first and second ordinary derivative by local agreement.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.erlangExponentialJets (W : ℝ → ℝ) (A B C a b p : ℝ)
    (h : ∀ x>0,W x=A*Real.exp (a*x)+B*Real.exp (b*x)+C*Real.exp (p*x))
    (x : ℝ) (hx : 0<x) :
    deriv W x=A*a*Real.exp (a*x)+B*b*Real.exp (b*x)+C*p*Real.exp (p*x) ∧
    iteratedDeriv 2 W x=A*a^2*Real.exp (a*x)+B*b^2*Real.exp (b*x)+C*p^2*Real.exp (p*x)  := by sorry
