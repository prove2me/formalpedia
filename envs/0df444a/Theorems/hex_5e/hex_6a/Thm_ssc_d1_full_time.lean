-- Prove2me | Theorems.hex_5e.hex_6a.Thm_ssc_d1_full_time
-- name    : ssc_d1_full_time
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:32:06.925924+00:00
-- url     : https://prove2.me/theorems/5e6a2d52-a917-5419-b35b-9581563deade
-- title:
--   Full truncated-ring Boolean tensor contraction theorem on Turing machines
-- statement:
--   For fixed resource constants and a uniform entry-evaluation Turing machine, a deterministic Turing machine contracts any admissible bipartite multigraph with $O(s)$ edges, polynomially many vertices and maximum degree at most $\lceil s^{9/10}\rceil$. Entries lie in $(\mathbb Z/2^{P_0}\mathbb Z)[V]/(V^\ell)$, with $1\leq P_0,\ell\leq Cs$. Evaluation may use $2^{A s^{9/10}}(s+\mathcal L)^b$ transitions and $(s+\mathcal L)^b$ tape cells. The contraction uses $2^{O(s/\sqrt{\log_2 s})}(s+\mathcal L)^{O(1)}$ transitions and polynomial tape space. Ports are ordered, parallel edges are distinct and isolated vertices contribute scalar entries.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-reduction.tex

import Definitions.hex_24.hex_95.Def_SscBranchWords
import Definitions.hex_9d.hex_ad.Def_SscGraphBuffers
import Definitions.hex_97.hex_e2.Def_SscPacketTermRun
import Definitions.hex_4f.hex_a7.Def_SscQueryLayout
import Definitions.hex_34.hex_82.Def_SscRootWorkflow
import Definitions.hex_10.hex_fa.Def_SscVisitClock
open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction Ssc.StackCode
set_option maxRecDepth 9000
set_option maxHeartbeats 1500000
attribute [local irreducible] RecursiveDriver.ordinary LeafBridge.work RootAdapters.params RootAdapters.first RootAdapters.final_

theorem ssc_d1_full_time (C A b vertexDegree : ℕ) (_hC : 0 < C) (_hA : 0 < A) (_hb : 0 < b)
    {q : ℕ} (evalM : Ssc.Machine q) :
    ∃ (q' : ℕ) (M : Ssc.Machine q') (c d : ℕ), 0 < c ∧
      ∀ (I : Ssc.D1.Input) (entry : Ssc.D1.Entry I),
        Ssc.D1.Admissible C vertexDegree I → Ssc.D1.Evaluates evalM A b I entry →
        let word := Ssc.D1.encode I
        let size := I.s+word.length+2
        ∃ t : ℕ, Ssc.HaltsUsing M word (fun out => out = Ssc.D1.record I (Ssc.D1.value I entry))
          t (size^d) ∧
          (t:ℝ) ≤ (size:ℝ)^d * (2:ℝ)^((c:ℝ)*Ssc.cspExponent I.s) := by sorry
