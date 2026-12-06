-- Prove2me | Theorems.hex_88.hex_2a.Thm_ssc_d1_array_interpolation
-- name    : ssc_d1_array_interpolation
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:37.950757+00:00
-- url     : https://prove2.me/theorems/882a00de-1fa4-515a-8239-d44b38d98148
-- title:
--   Divided differences over the truncated coefficient ring
-- statement:
--   The executable divided-difference interpolation recovers all polynomial coefficients over a commutative ring when its supplied point differences are inverted and the samples are correct.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, interpolation algorithm. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_35.hex_b4.Def_SscArrayInterpolation

theorem ssc_d1_array_interpolation {A B R : Type} [CommRing R] [Nontrivial R] (ops : Ssc.D1.RingCode B) (read : B → R)
    (correct : ops.Correct read) (embed : A → B) (invDiff : A → A → B) (rows : List (A × B)) (F : Polynomial R)
    (degree : F=0 ∨ F.natDegree < rows.length)
    (inverses : rows.Pairwise (fun a b => (read (embed b.1)-read (embed a.1))*read (invDiff b.1 a.1)=1))
    (values : ∀ v∈rows, read v.2=F.eval (read (embed v.1))) :
    Ssc.D1.RingCode.readPolynomial read (Ssc.D1.RingCode.interpolate ops embed invDiff rows)=F := by sorry
