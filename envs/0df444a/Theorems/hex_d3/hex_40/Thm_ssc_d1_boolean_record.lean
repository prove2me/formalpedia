-- Prove2me | Theorems.hex_d3.hex_40.Thm_ssc_d1_boolean_record
-- name    : ssc_d1_boolean_record
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:19.104079+00:00
-- url     : https://prove2.me/theorems/d3404909-b165-57f7-acc6-555fdbb624d7
-- title:
--   The full contraction's output bits satisfy the Boolean residue convention
-- statement:
--   At truncation length one, the general representation contains exactly the precision-many little-endian bits of the Boolean contraction modulo the power of two. This includes small and zero precisions and does not assume either contraction algorithm.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, specialization of the output encoding. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-reduction.tex

import Definitions.hex_2b.hex_2b.Def_SscBooleanLift

theorem ssc_d1_boolean_record {l r e : ℕ} (s prec : ℕ) (G : Ssc.Network l r e) :
    Ssc.residueAnswer prec (Ssc.contraction G)
      (Ssc.D1.record (Ssc.D1.booleanLift s prec G)
        (Ssc.D1.value (Ssc.D1.booleanLift s prec G) (Ssc.D1.booleanEntry s prec G))) := by sorry
