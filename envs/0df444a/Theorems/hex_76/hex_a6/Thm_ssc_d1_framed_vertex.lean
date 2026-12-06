-- Prove2me | Theorems.hex_76.hex_a6.Thm_ssc_d1_framed_vertex
-- name    : ssc_d1_framed_vertex
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:17.536891+00:00
-- url     : https://prove2.me/theorems/76a64e37-5fdb-528f-bb30-c50a7adbaf8c
-- title:
--   A single TM prepares and evaluates an original vertex while protecting the source
-- statement:
--   On the true vertex query with a marked unary workspace margin, a single finite-control TM copies the word, clears the margin and invokes the specified entry evaluator. It returns the exact coefficient bits, preserves all cells before the call's work area and pays the explicitly bounded preparation plus the evaluator's true transitions.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, protected vertex calls. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_b7.hex_c1.Def_SscContraction
import Definitions.hex_ba.hex_24.Def_SscCallFrame

theorem ssc_d1_framed_vertex {q : ℕ} (M : Ssc.Machine q) (A b : ℕ) (I : Ssc.D1.Input) (entry : Ssc.D1.Entry I)
    (positive : 0<I.s) (ev : Ssc.D1.Evaluates M A b I entry) (v : Ssc.D1.Vertex I) (args : List Bool)
    (arity : args.length=(Ssc.D1.ports I v).length) (left : List Ssc.Symbol) (base : ℤ) :
    let word := Ssc.D1.query I v args
    let n := word.length
    let N := I.s+(Ssc.D1.encode I).length+2
    let space := N^b
    let bits := I.ell*I.prec
    let origin := base+n+1+space
    let hi := max (base+2*n+space+1) (((space:ℤ)+bits)+origin)
    let time := n*(2*(n+space)+6)+3+2*space
    let raw := Ssc.copyCfg 0 .blank left (word++ .blank::List.replicate space .zero++List.replicate n .blank) base
    let start := Ssc.liftPos (Ssc.firstLabel q) (Ssc.liftPos (Ssc.firstLabel 1) raw)
    let code := Ssc.sequenceTM Ssc.frameMachine M
    let prepared := ((⟨0,Ssc.frameTape word left space⟩ : Ssc.Cfg q),origin)
    ∃ t finish, Ssc.Segment code base hi start (time+t) (Ssc.liftPos (Ssc.secondLabel 37) finish) ∧
      Turing.TM0.step code (Ssc.liftPos (Ssc.secondLabel 37) finish).1=none ∧
      Ssc.outputAt (Ssc.liftPos (Ssc.secondLabel 37) finish).1 (Ssc.D1.record I (entry v args)) ∧
      (t:ℝ)≤(N:ℝ)^b*(2:ℝ)^((A:ℝ)*(I.s:ℝ)^(9/10:ℝ)) ∧
      ∀ addr : ℤ, addr < base+n+1 → Ssc.cell finish addr=Ssc.cell prepared addr := by sorry
