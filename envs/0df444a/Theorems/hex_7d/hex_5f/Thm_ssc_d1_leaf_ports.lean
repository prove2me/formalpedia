-- Prove2me | Theorems.hex_7d.hex_5f.Thm_ssc_d1_leaf_ports
-- name    : ssc_d1_leaf_ports
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:23.740438+00:00
-- url     : https://prove2.me/theorems/7d5f30f7-f7c3-5860-a87f-c53e84602fbb
-- title:
--   Selecting a recursive vertex's ordered arguments
-- statement:
--   The port reader returns exactly the incident assignment bits in graph order, with the tagged entry and later records still on the input stream.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_94.hex_82.Def_SscPortGatherBounds
import Definitions.hex_b9.hex_2b.Def_SscVertexRecords

open Ssc Ssc.D1 Ssc.WordCode

theorem ssc_d1_leaf_ports {l r d k e : ℕ} (tag : VertexRecord l r d k) (ports : List (Fin e))
    (x : Fin e→Bool) (tail : List Bool) (s : Store 8)
    (src : s 0=VertexRecord.withPorts ports tag++tail) (input : s 1=List.ofFn x) :
    PortGather.program.proc.result s 0=tag.write++tail ∧ PortGather.program.proc.result s 2=ports.map x := by sorry
