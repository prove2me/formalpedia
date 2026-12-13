-- Prove2me | Theorems.hex_b8.hex_32.Thm_KLP2012_Bridges_controlledHJBOneCell
-- name    : KLP2012.Bridges.controlledHJBOneCell
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:29:21.873517+00:00
-- url     : https://prove2.me/theorems/b8327684-0107-5885-a1b1-52e070c9f0bb
-- title:
--   One-cell controlled HJB budget
-- statement:
--   In the allowed-rate inequality use the realized discounted payment, divided by the left discount and the cell width. It is in the prescribed rate interval, leaving only the source and Taylor remainder bounds.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open MeasureTheory Set Filter
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.controlledHJBOneCell {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (M L : ℝ) (hM : ∀ z, ‖deriv f z‖≤M)
    (hL : ∀ y z : ℝ, ‖deriv f y-deriv f z‖≤L*‖y-z‖) (hL0 : 0≤L)
    (x j d : Ω → ℝ) (A : Set Ω) (hAm : MeasurableSet A)
    (h q δ e₀ e₁ : ℝ) (hh : 0<h) (hδ : 0≤δ)
    (hd : ∀ ω,0≤d ω ∧ d ω≤δ*h)
    (hp₀ : 0≤e₀) (hp₁ : 0≤e₁) (hp : e₁≤e₀)
    (G : ℝ → ℝ)
    (hHJB : ∀ ω ∈ A,∀ r∈Icc (0:ℝ) δ, G (x ω)+r*(1-deriv f (x ω))≤0)
    (hR : ∀ ω, ‖f (x ω+j ω-d ω)-f (x ω+j ω)+d ω*deriv f (x ω)‖≤
      d ω*min (2*M) (L*(‖j ω‖+d ω)))
    (hH : IntegrableOn (fun ω=> e₀*h*G (x ω)) A P)
    (hS : IntegrableOn (fun ω=> e₁*f (x ω+j ω)-e₀*f (x ω)) A P)
    (hV : IntegrableOn (fun ω=> e₁*f (x ω+j ω-d ω)-e₀*f (x ω)+e₁*d ω) A P)
    (hE : IntegrableOn (fun ω=>e₁*(δ*h)*min (2*M) (L*(‖j ω‖+δ*h))) A P)
    (hSbound : (∫ ω in A,e₁*f (x ω+j ω)-e₀*f (x ω) ∂P) ≤
      (∫ ω in A,e₀*h*G (x ω) ∂P)+q) :
    (∫ ω in A, e₁*f (x ω+j ω-d ω)-e₀*f (x ω)+e₁*d ω ∂P) ≤
      q+∫ ω in A,e₁*(δ*h)*min (2*M) (L*(‖j ω‖+δ*h)) ∂P  := by sorry
