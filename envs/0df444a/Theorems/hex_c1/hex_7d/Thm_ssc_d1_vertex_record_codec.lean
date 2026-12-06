-- Prove2me | Theorems.hex_c1.hex_7d.Thm_ssc_d1_vertex_record_codec
-- name    : ssc_d1_vertex_record_codec
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:13.681863+00:00
-- url     : https://prove2.me/theorems/c17d0050-fbe1-5abc-8006-c5cba3259ddd
-- title:
--   Self-delimiting original and created vertex records
-- statement:
--   Parsing a tagged original index or a complete packet descriptor with creation precision and width recovers the original object and leaves all subsequent bits available.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, immutable descriptor format. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_b9.hex_2b.Def_SscVertexRecords

theorem ssc_d1_vertex_record_codec (l r d k : ℕ) (z : Ssc.D1.VertexRecord l r d k) (tail : List Bool) :
    Ssc.D1.VertexRecord.parse l r d k (z.write++tail)=some (z,tail) := by sorry
