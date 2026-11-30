-- Prove2me | Theorems.hex_c6.hex_8c.Thm_Kyprianou_Ch05_compactPolynomialMomentData
-- name    : Kyprianou.Ch05.compactPolynomialMomentData
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T15:58:10.532475+00:00
-- url     : https://prove2.me/theorems/c68c9205-04c5-4e92-a2f4-ddd88fbc5336
-- title:
--   compactPolynomialMomentData
-- statement:
--   Polynomial tests are integrable and their integrals converge when all integer moments converge.
-- source:
--   Kyprianou (2006), Theorem 5.13, compact moment proof.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

theorem Kyprianou.Ch05.compactPolynomialMomentData {I : Type} (l : Filter I)
    (N : I → Measure Real) (R : Measure Real)
    (hi : ∀ (i : I) (n : Nat), Integrable (fun z : Real => z^n) (N i))
    (hiR : ∀ n : Nat, Integrable (fun z : Real => z^n) R)
    (hmom : ∀ n : Nat, Tendsto (fun i => ∫ z : Real, z^n ∂(N i)) l
      (nhds (∫ z : Real, z^n ∂ R)))
    (p : Polynomial Real) :
    (∀ i, Integrable (fun z => p.eval z) (N i)) ∧
    Integrable (fun z => p.eval z) R ∧
    Tendsto (fun i => ∫ z, p.eval z ∂(N i)) l
      (nhds (∫ z, p.eval z ∂ R)) := by sorry
