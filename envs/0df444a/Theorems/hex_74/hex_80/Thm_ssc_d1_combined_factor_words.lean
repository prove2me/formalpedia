-- Prove2me | Theorems.hex_74.hex_80.Thm_ssc_d1_combined_factor_words
-- name    : ssc_d1_combined_factor_words
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:42.929522+00:00
-- url     : https://prove2.me/theorems/7480b726-53a8-533b-9083-8e82561a9872
-- title:
--   Exhaustive enumeration of monic factor pairs
-- statement:
--   Searching one binary word and each of its proper splits finds precisely the positive-degree monic factors of the candidate.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_1e.hex_12.Def_SscSplitSearch

open Ssc Ssc.D1 Ssc.D1.SplitSearch

theorem ssc_d1_combined_factor_words {n} (w : Fin n→Bool) :
    ((RingCode.bitWords n).any (fun c=>existsSplit (List.ofFn c) (List.ofFn w)))=hasWordFactor w := by sorry
