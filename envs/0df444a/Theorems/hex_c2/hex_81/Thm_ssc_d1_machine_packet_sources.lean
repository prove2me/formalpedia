-- Prove2me | Theorems.hex_c2.hex_81.Thm_ssc_d1_machine_packet_sources
-- name    : ssc_d1_machine_packet_sources
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:07:33.951578+00:00
-- url     : https://prove2.me/theorems/c28122ca-b742-544b-a2d8-43a1bddbd0d5
-- title:
--   Compute the source product on tape
-- statement:
--   The machine consumes each serialized source and returns its product times the supplied coefficient.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_13.hex_59.Def_SscSourceRun

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.Block Ssc.D1.WordRing Ssc.D1.WordPlan Ssc.D1.CoefficientProgram
open Ssc.D1.SourceMachine

theorem ssc_d1_machine_packet_sources {v w : ℕ} {A R : Type} [CommRing R] (K : Kernel v)
    (params : Store v) (ops : RingCode A) (c : TapeCodec A) (one : A) (valid : Implements K params ops c.write)
    (fixed : ∀x,(c.write x).length=w) (read : A→R) (alg : ops.Correct read) (unit : read one=1) (inj : Function.Injective read)
    (bits rest : List Bool) (xs : List (ℕ×PortForm A)) (coefficient : A) (s : Store (v+32))
    (f : Frame (w:=w) K params ops c bits s) (raw : s (publicPort v 0)=((TapeCodec.natural.pair (TapeCodec.form c)).list).write xs++rest)
    (initial : s (publicPort v 20)=c.write coefficient) :
    let t := (SourceMachine.program K).proc.result s
    Frame (w:=w) K params ops c bits t ∧ t (publicPort v 0)=rest ∧ t (publicPort v 20)=
      c.write (ops.mul coefficient (xs.foldr (fun p y=>ops.mul (ops.power one (ops.formAt bits p.2) p.1) y) one)) := by sorry
