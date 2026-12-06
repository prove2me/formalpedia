-- Prove2me | Theorems.hex_73.hex_e3.Thm_ssc_d1_protected_input
-- name    : ssc_d1_protected_input
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:26.224238+00:00
-- url     : https://prove2.me/theorems/73e36c16-358d-50ed-9dc1-b433dbe2f1d4
-- title:
--   Run the supplied vertex evaluator on an ordinary encoded query with its input saved
-- statement:
--   A single fixed finite-control machine starts on the actual serialized vertex query, builds both tracks and runs the supplied vertex evaluator. Its work track returns the specified coefficients, every symbol of the original input is preserved on the alternating track, and the transition overhead is quadratic initialization plus at most twice the original evaluation budget.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, calling the entry-evaluation TM. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_5a.hex_d0.Def_SscSpreadTape
import Definitions.hex_e3.hex_21.Def_SscPost
import Definitions.hex_b7.hex_c1.Def_SscContraction

theorem ssc_d1_protected_input {q : ℕ} (M : Ssc.Machine q) (A b : ℕ) (I : Ssc.D1.Input) (entry : Ssc.D1.Entry I)
    (positive : 0<I.s) (evaluation : Ssc.D1.Evaluates M A b I entry) (v : Ssc.D1.Vertex I)
    (args : List Bool) (arity : args.length=(Ssc.D1.ports I v).length) :
    let word := Ssc.D1.query I v args
    let n := word.length
    let N := I.s+(Ssc.D1.encode I).length+2
    let space := N^b
    let base : ℤ := 1-(n:ℤ)
    let lo := min (-(n:ℤ)-1) (base-2*space)
    let hi := max ((n:ℤ)+1) (base+2*((space:ℤ)+I.ell*I.prec))
    let code := Ssc.sequenceTM Ssc.spreadMachine (Ssc.trackMachine M)
    ∃ (steps : ℕ) (finish : Ssc.Cfg (159+(Ssc.trackStates q+1)) × ℤ),
      Ssc.Segment code lo hi (Turing.TM0.init word,0) steps finish ∧
      Turing.TM0.step code finish.1=none ∧ Ssc.trackOutputAt finish.1 (Ssc.D1.record I (entry v args)) ∧
      (steps:ℝ)≤3*(n:ℝ)*((n:ℝ)+1)+2*(n:ℝ)+4+
        2*((N:ℝ)^b*(2:ℝ)^((A:ℝ)*(I.s:ℝ)^(9/10:ℝ))) ∧
      ∀ j : ℤ, Ssc.cell finish (-(n:ℤ)+2*j)=Ssc.cell ((Turing.TM0.init word : Ssc.Cfg q),0) j := by sorry
