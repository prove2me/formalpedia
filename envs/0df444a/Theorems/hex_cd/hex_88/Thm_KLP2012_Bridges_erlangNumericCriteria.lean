-- Prove2me | Theorems.hex_cd.hex_88.Thm_KLP2012_Bridges_erlangNumericCriteria
-- name    : KLP2012.Bridges.erlangNumericCriteria
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:30:16.952178+00:00
-- url     : https://prove2.me/theorems/cd88aa18-beba-52f2-8ab4-62ebfe05bbb7
-- title:
--   Uniform positive curvature and strict shifted slope certificates
-- statement:
--   Use the exact exponential intervals to certify a globally positive tangent lower bound for curvature and strictly greater than one for the selected shifted slope.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open Set
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.erlangNumericCriteria
    (A B C u v : ℝ)
    (hA : A ∈ Icc (0.0119619:ℝ) 0.0119621) (hB : B ≤ (0.0011267:ℝ))
    (hC : C ∈ Icc (0.0007156:ℝ) 0.0007158)
    (hu : u ∈ Icc (1.4277217:ℝ) 1.4277220)
    (hv : v ∈ Icc (0.1151322:ℝ) 0.1151324)
    (Q R a b : ℝ)
    (hQ : 0≤Q) (hQ' : Q≤(1.00251:ℝ)) (hR : (1.01823:ℝ)≤R)
    (ha : a≤-(6259/1000:ℝ)) (hb : -(157/10000:ℝ)≤b) :
    (∀ x≥0, 0<A*Real.exp (-u*x)-B+C*Real.exp (v*x)) ∧
    1 < -Q*Real.exp a+R*Real.exp b  := by sorry
