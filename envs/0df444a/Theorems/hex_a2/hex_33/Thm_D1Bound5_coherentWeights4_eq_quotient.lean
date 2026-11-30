-- Prove2me | Theorems.hex_a2.hex_33.Thm_D1Bound5_coherentWeights4_eq_quotient
-- name    : D1Bound5.coherentWeights4_eq_quotient
-- status  : Proved
-- author  : @tp
-- created : 2026-10-23T22:59:29.243654+00:00
-- url     : https://prove2.me/theorems/a2331232-2248-4a0c-95ac-4e2b15282087
-- title:
--   Coherent Weights4 eq quotient
-- statement:
--   Auxiliary result `coherentWeights4_eq_quotient` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/CoherentPolynomialWeights.lean, lines 66-91, SHA-256 f098961571ae9eda9b1aeb7c0bb7cf7d0b039a9b7e5f64da44f922daabe473a5. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Sym.Basic
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Definitions.hex_ea.hex_fc.Def_D1Bound5_CoherentPolynomialWeights_Definitions

section
open Finset

namespace D1Bound5

















theorem _root_.D1Bound5.coherentWeights4_eq_quotient
    {F : Type*} [Field F] (a : Fin 4 → F) (hinj : Function.Injective a)
    (i : Fin 4) :
    coherentWeights4 a i = coherentVandermonde4 a * (a i) ^ (4 - 2) /
      (∏ j ∈ Finset.univ.erase i, (a i - a j)) := by sorry













end D1Bound5
end
