-- Prove2me | Theorems.hex_a6.hex_a2.Thm_ssc_d1_packed_interpolant
-- name    : ssc_d1_packed_interpolant
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:08:42.172145+00:00
-- url     : https://prove2.me/theorems/a6a22a90-739e-5110-84b9-c7860559a6b1
-- title:
--   Exact packed coefficients at the binary sample points
-- statement:
--   On the table of valid binary-point samples, the compiled program writes exactly the padded coefficients of the contraction's reference interpolant.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_4c.hex_58.Def_SscSampleInterpolation

open Ssc Ssc.D1 Ssc.D1.WordRing
attribute [local irreducible] Ssc.D1.InterpolationMachine.program

theorem ssc_d1_packed_interpolant {f : Polynomial ℤ} (mon : f.Monic) (irr : Irreducible (f.map (Int.castRingHom (ZMod 2))))
    (d k p : ℕ) (dim : f.natDegree=d+1) (low : Vector (Scalars p) (d+1))
    (coef : ∀ i : Fin (d+1),low.get i=(f.coeff i.val:Scalars p))
    (values : (Fin (d+1)→Bool)→SampleBlock d k (p+1)) (F : Polynomial (modularTower f (k+1) (p+1)))
    (bound : F.natDegree<2^(d+1)) (samples : ∀ i, RingCode.decodeTower f (p+1) (values i)=F.eval (samplePoint f (k+1) (p+1) i)) :
    let K := CoefficientMachine.tower
    let params := CoefficientMachine.parameters d k (p+1) low
    let enc := (TapeCodec.block d k (p+1)).write
    ∀ s : WordCode.Store ((139+32)+32), (∀j∈K.settings,s (PivotTable.parameter j)=params j) →
      s (PivotTable.outer 139 0)=PivotTable.packed enc (InterpolationMachine.sampleRows low values) →
      (s (PivotTable.outer 139 3)).length=2^(d+1) →
      (s (PivotTable.outer 139 5)).length=(k+1)*((d+1)*(p+1)) →
      (s (PivotTable.outer 139 6)).length=p+1 → (s (PivotTable.outer 139 7)).length=d →
      s (PivotTable.outer 139 8)=enc (RingCode.towerScalar low 1) →
      (InterpolationMachine.program K).proc.result s (PivotTable.outer 139 6)=
        (RingCode.towerInterpolant low values).flatMap enc := by sorry
