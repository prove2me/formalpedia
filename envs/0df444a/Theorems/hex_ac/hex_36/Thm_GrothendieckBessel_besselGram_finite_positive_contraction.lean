-- Prove2me | Theorems.hex_ac.hex_36.Thm_GrothendieckBessel_besselGram_finite_positive_contraction
-- name    : GrothendieckBessel.besselGram_finite_positive_contraction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:50:40.14863+00:00
-- url     : https://prove2.me/theorems/ac36b1c1-7e4d-50dd-bfcb-a271ce605869
-- title:
--   Grothendieck Bessel: bessel Gram finite positive contraction
-- statement:
--   A Bessel sequence with bound one has a finite positive-contraction Gram kernel.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/AbstractBessel.lean#L49-L57
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/AbstractBessel.lean#L49-L57

import Definitions.hex_d4.hex_a2.Def_Lean_Code_UnitIntervalRealization
import Definitions.hex_a5.hex_a7.Def_Lean_Code_AbstractBessel
set_option autoImplicit true
noncomputable section
open scoped BigOperators ComplexConjugate
open GrothendieckBessel
universe u

theorem GrothendieckBessel.besselGram_finite_positive_contraction
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : ℕ → H) (hx : BesselSequenceBoundOne x) :
    FiniteHermitianPositiveContraction (besselGram x) := by sorry
