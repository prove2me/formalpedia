-- Prove2me | Theorems.hex_89.hex_7f.Thm_Kyprianou_Ch05_finiteIntervalUniformIntegralErrorV1
-- name    : Kyprianou.Ch05.finiteIntervalUniformIntegralErrorV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:34:42.05701+00:00
-- url     : https://prove2.me/theorems/897f65b3-fb32-5953-9acd-24513130bafd
-- title:
--   Uniform integrand errors vanish when interval masses remain bounded
-- statement:
--   Uniform integrand errors vanish when interval masses remain bounded
-- source:
--   Kyprianou (2006), Theorem 5.16

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.finiteIntervalUniformIntegralErrorV1 {I : Type} (l : Filter I) (M : I → Measure Real) (a b : Real)
    (F : I → Real → Real) (g : Real → Real) (C : Real)
    (hfin : ∀ᶠ i in l, M i (Ioc a b) < ⊤)
    (hC : ∀ᶠ i in l, (M i (Ioc a b)).toReal ≤ C)
    (hi : ∀ᶠ i in l, IntegrableOn (F i) (Ioc a b) (M i) ∧
      IntegrableOn g (Ioc a b) (M i))
    (hu : ∀ e : Real, 0 < e → ∀ᶠ i in l, ∀ z ∈ Ioc a b, |F i z-g z| ≤ e) :
    Tendsto (fun i => (∫ z in Ioc a b, F i z ∂M i) - ∫ z in Ioc a b, g z ∂M i)
      l (nhds 0) := by sorry
