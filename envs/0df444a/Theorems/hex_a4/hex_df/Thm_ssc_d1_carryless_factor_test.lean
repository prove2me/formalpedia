-- Prove2me | Theorems.hex_a4.hex_df.Thm_ssc_d1_carryless_factor_test
-- name    : ssc_d1_carryless_factor_test
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:49.45273+00:00
-- url     : https://prove2.me/theorems/a4dfc7d4-a1c8-584d-9da2-f22d7de6ef91
-- title:
--   Meaning of the carryless factor test
-- statement:
--   The bit-string predicate computed by the machine is equal to the coefficientwise factor predicate.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_81.hex_ad.Def_SscBinaryPolynomials

open Ssc.D1 Ssc.D1.BinaryPolynomial

theorem ssc_d1_carryless_factor_test {l r n} (split : l+r=n) (v : Fin l→Bool) (u : Fin r→Bool) (w : Fin n→Bool) :
    testProduct (List.ofFn v) (List.ofFn u) (List.ofFn w)=factorMatch v u w := by sorry
