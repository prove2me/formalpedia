-- Prove2me | Theorems.hex_c1.hex_92.Thm_ssc_d1_modulus_output
-- name    : ssc_d1_modulus_output
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:54.018254+00:00
-- url     : https://prove2.me/theorems/c192fc69-6edd-51b3-bde7-720855e22098
-- title:
--   Contraction output with the computed extension polynomial
-- statement:
--   For an admissible input the deterministic modulus search selects an extension on which the recursive evaluator returns the original bits. The complete candidate-factor space is polynomial in the scaling parameter.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, deterministic initialization on the original input. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_eb.hex_52.Def_SscModulusSearch
import Definitions.hex_14.hex_d7.Def_SscSchedule

theorem ssc_d1_modulus_output (C b : ℕ) (hC : 0<C) (I : Ssc.D1.Input) (entry : Ssc.D1.Entry I) (admissible : Ssc.D1.Admissible C b I) :
    let e := Ssc.D1.extensionDegree C I.s
    ∃ w : Fin e → Bool, Ssc.D1.selectModulus e=some w ∧
      ∃ mon : (Ssc.D1.wordPolynomial (R:=ℤ) w).Monic,
        Ssc.D1.treeOutput I entry mon=Ssc.D1.record I (Ssc.D1.value I entry) ∧
        (e-1)*(2^e)^2 ≤ e*(2*(2*(C*I.s)*(I.s+1)+1))^2 := by sorry
