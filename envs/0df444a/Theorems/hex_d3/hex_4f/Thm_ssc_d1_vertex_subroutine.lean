-- Prove2me | Theorems.hex_d3.hex_4f.Thm_ssc_d1_vertex_subroutine
-- name    : ssc_d1_vertex_subroutine
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:06.688575+00:00
-- url     : https://prove2.me/theorems/d34f6f5d-05f0-5b86-9914-d6a0922309df
-- title:
--   Running the supplied entry machine preserves the recursive caller's tape
-- statement:
--   On a prepared copy of the encoded vertex query the entry TM emits the full coefficient word with its original transition bound. The outer contraction machine may retain arbitrary data outside the designated interval.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, entry routines inside recursion. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_b7.hex_c1.Def_SscContraction
import Definitions.hex_a1.hex_8b.Def_SscTapeInterval

theorem ssc_d1_vertex_subroutine {q : ℕ} (M : Ssc.Machine q) (A b : ℕ) (I : Ssc.D1.Input) (entry : Ssc.D1.Entry I)
    (ev : Ssc.D1.Evaluates M A b I entry) (v : Ssc.D1.Vertex I) (args : List Bool) (arity : args.length=(Ssc.D1.ports I v).length)
    (base : ℤ) (start : Ssc.Cfg q × ℤ) :
    let N := I.s+(Ssc.D1.encode I).length+2
    let space := N^b
    let bits := I.ell*I.prec
    Ssc.SameInterval base (-(space:ℤ)) ((space:ℤ)+bits) (Turing.TM0.init (Ssc.D1.query I v args),0) start →
      ∃ (t : ℕ) (finish : Ssc.Cfg q × ℤ),
        Ssc.Segment M (-(space:ℤ)+base) (((space:ℤ)+bits)+base) start t finish ∧
        Turing.TM0.step M finish.1=none ∧ Ssc.outputAt finish.1 (Ssc.D1.record I (entry v args)) ∧
        (t:ℝ)≤(N:ℝ)^b*(2:ℝ)^((A:ℝ)*(I.s:ℝ)^(9/10:ℝ)) ∧
        ∀ addr : ℤ, (addr < -(space : ℤ) + base ∨ (space : ℤ) + (bits : ℤ) + base < addr) →
          Ssc.cell finish addr = Ssc.cell start addr := by sorry
