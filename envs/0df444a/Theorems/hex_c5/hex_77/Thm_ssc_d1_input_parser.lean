-- Prove2me | Theorems.hex_c5.hex_77.Thm_ssc_d1_input_parser
-- name    : ssc_d1_input_parser
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:35.330621+00:00
-- url     : https://prove2.me/theorems/c577cebf-8346-55fd-8b00-e41b8a07da19
-- title:
--   Decode the entire original ordered-port input
-- statement:
--   The executable decoder returns all six numeric fields, the two sides, every incident edge in order and each full vertex description. It consumes exactly the original encoding with any continuation.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, ordered input and vertex query decoding. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_da.hex_f8.Def_SscNetworkReader

theorem ssc_d1_input_parser (I : Ssc.D1.Input) (tail : List Ssc.Symbol) :
    Ssc.D1.Reader.network (Ssc.D1.encode I++tail)=some (I,tail) := by sorry
