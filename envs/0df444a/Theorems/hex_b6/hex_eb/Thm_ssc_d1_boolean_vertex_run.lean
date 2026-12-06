-- Prove2me | Theorems.hex_b6.hex_eb.Thm_ssc_d1_boolean_vertex_run
-- name    : ssc_d1_boolean_vertex_run
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:03:29.558666+00:00
-- url     : https://prove2.me/theorems/b6eb37eb-33e3-5e28-bc19-2f8926685002
-- title:
--   Correct output of the Boolean vertex program
-- statement:
--   For every Boolean network, vertex, argument and precision, the fixed program produces the coefficient record of its specified entry.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-reduction.tex

import Definitions.hex_8c.hex_e7.Def_SscVertexValue
import Definitions.hex_2b.hex_2b.Def_SscBooleanLift
import Definitions.hex_fb.hex_74.Def_SscStackIO

open Ssc Ssc.D1
attribute [local irreducible] Ssc.D1.VertexProgram.evaluator

theorem ssc_d1_boolean_vertex_run {l r e : ℕ} (s p : ℕ) (G : Network l r e)
    (v : Vertex (booleanLift s p G)) (args : List Bool) :
    VertexProgram.evaluator.result (StackCode.initialBanks 19 (query (booleanLift s p G) v args)) 0 =
      record (booleanLift s p G) (booleanEntry s p G v args) := by sorry
