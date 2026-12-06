-- Prove2me | Theorems.hex_83.hex_4f.Thm_ssc_d1_recursive_machine_trace
-- name    : ssc_d1_recursive_machine_trace
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:24:22.189946+00:00
-- url     : https://prove2.me/theorems/834f2436-4a6a-56ef-bb76-3e67811adb11
-- title:
--   Machine running time of a bounded trace
-- statement:
--   Convert the recursive driver trace with genuine entry-machine calls into a time- and space-bounded finite-control run.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_fe.hex_08.Def_SscContractTrace
import Definitions.hex_97.hex_e2.Def_SscPacketTermRun
import Definitions.hex_b1.hex_a5.Def_SscVisitGraph
open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction Ssc.StackCode Ssc.StackCode.Workflow
set_option maxRecDepth 8000
attribute [local irreducible] RecursiveDriver.ordinary LeafBridge.work

theorem ssc_d1_recursive_machine_trace {q} (evalM : Machine q) (alu : BinaryMagnitude.Sound) :
    ∃D,∀ {d k C A b vdeg} (I : Input) (entry : Entry I) (w : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) w).Monic),
    Admissible C vdeg I → Evaluates evalM A b I entry → I.ell=k+1 →
    ∀cutoff points B,let ctx := packed (VisitGraph.ctx k cutoff points I w).fields
    let leaf := VisitGraph.native I entry w mon k B cutoff
    2≤B → (I.s+(encode I).length+2)^b≤B → ctx.length≤B →
    ∀first last n,DriverTrace.Trace (ContractTrace.Step alu ctx B leaf) first last n →
      ContractTrace.route first=some false → ContractTrace.route last=none →
    ∃t≤n*(B^D*2^(ReachableLeaf.vertexWidth C A I.s+cutoff)+1),(RecursiveDriver.machine alu evalM).Returns (B^D)
      (ContractTrace.bank alu ctx first) t (ContractTrace.bank alu ctx last) := by sorry
