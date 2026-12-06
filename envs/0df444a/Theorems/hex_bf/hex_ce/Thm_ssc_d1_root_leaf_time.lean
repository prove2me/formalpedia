-- Prove2me | Theorems.hex_bf.hex_ce.Thm_ssc_d1_root_leaf_time
-- name    : ssc_d1_root_leaf_time
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:17:32.306032+00:00
-- url     : https://prove2.me/theorems/bfce9b5f-70ff-5dca-9a09-2631b4a0e57a
-- title:
--   D.1 on small root graphs
-- statement:
--   The direct four-symbol TM attains the full D.1 time and space bounds whenever the original graph meets the leaf criterion or its scale is below any fixed cutoff.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_79.hex_cb.Def_SscReachableLeaf

open Ssc Ssc.D1 Ssc.D1.ReachableLeaf

theorem ssc_d1_root_leaf_time (C A b vdeg cutoff : ℕ) (density : 0<C) {q} (M : Machine q) :
    ∃ (states : ℕ) (solver : Machine states) (c D : ℕ),0<c ∧
      ∀ (I : Input) (entry : Entry I),Admissible C vdeg I → Evaluates M A b I entry →
        I.s≤cutoff ∨ I.edges≤leafThreshold I.s (Nat.clog 2 I.s) →
        let N := I.s+(encode I).length+2
        ∃ t,HaltsUsing solver (encode I) (fun bits=>bits=record I (value I entry)) t (N^D) ∧
          (t:ℝ)≤(N:ℝ)^D*(2:ℝ)^((c:ℝ)*cspExponent I.s) := by sorry
