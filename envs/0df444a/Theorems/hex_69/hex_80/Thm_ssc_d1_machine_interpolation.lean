-- Prove2me | Theorems.hex_69.hex_80.Thm_ssc_d1_machine_interpolation
-- name    : ssc_d1_machine_interpolation
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:08:27.504336+00:00
-- url     : https://prove2.me/theorems/6980368a-e527-5a5f-9a52-cb048aa43c89
-- title:
--   Compiled interpolation over a coefficient extension
-- statement:
--   From a fixed-width table of samples whose point differences are images of units, the compiled program returns a coefficient list for the sampled polynomial.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_cb.hex_49.Def_SscInterpolationMachine
import Definitions.hex_71.hex_ca.Def_SscExtension

open Ssc Ssc.D1 Ssc.D1.WordRing

theorem ssc_d1_machine_interpolation {v w m : ℕ} {A R : Type} [CommRing R] [Nontrivial R]
    (p d : ℕ) (f : Polynomial (Scalars p)) (mon : f.Monic) (dim : f.natDegree=d+1) (irr : Irreducible (f.map (reduction p)))
    (embed : AdjoinRoot f→+*R) (K : Kernel v) (params : WordCode.Store v) (ops : RingCode A) (enc : A→List Bool)
    (valid : Implements K params ops enc) (fixed : ∀ a,(enc a).length=w) (zero : enc ops.zero=List.replicate w false)
    (read : A→R) (alg : ops.Correct read) (inj : Function.Injective read) (one : A) (unit : read one=1)
    (xs : List (A×A)) (positive : xs.length=m+1) (F : Polynomial R) (degree : F=0 ∨ F.natDegree<xs.length)
    (pairs : xs.Pairwise (fun a b=>∃ y : AdjoinRoot f, IsUnit y ∧ read b.1-read a.1=embed y))
    (samples : ∀ z∈xs, read z.2=F.eval (read z.1)) (s : WordCode.Store ((v+32)+32))
    (config : ∀j∈K.settings,s (PivotTable.parameter j)=params j)
    (raw : s (PivotTable.outer v 0)=PivotTable.packed enc xs) (count : (s (PivotTable.outer v 3)).length=xs.length)
    (width : (s (PivotTable.outer v 5)).length=w) (precision : (s (PivotTable.outer v 6)).length=p+1)
    (extension : (s (PivotTable.outer v 7)).length=d) (oneReg : s (PivotTable.outer v 8)=enc one) :
    ∃ cs, (InterpolationMachine.program K).proc.result s (PivotTable.outer v 6)=cs.flatMap enc ∧
      cs.length=xs.length ∧ RingCode.readPolynomial read cs=F := by sorry
