-- Prove2me | Theorems.hex_99.hex_2f.Thm_Auto_integrable_re_trace_mul
-- name    : Auto.integrable_re_trace_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T18:42:05.004885+00:00
-- url     : https://prove2.me/theorems/992f1975-e5fa-4e7b-bdb3-48aa6689279e
-- title:
--   Auto: integrable re trace mul
-- statement:
--   The Auto construction uses the integrable re trace mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-triangular/blob/670ecd489621258be7e18ae71dbb3c43a1afec04/Triangular/Auto/TriangularHT.lean#L1683-L1688
-- source:
--   https://github.com/roos-j/lean-triangular/blob/670ecd489621258be7e18ae71dbb3c43a1afec04/Triangular/Auto/TriangularHT.lean#L1683-L1688

module
public import Mathlib
public import Definitions.hex_68.hex_93.Def_Triangular_Defs
public import Definitions.hex_f5.hex_87.Def_Triangular_Auto_TriangularHT
set_option autoImplicit true
@[expose] public section
public section
public section
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ENNReal NNReal
open Matrix MeasureTheory Filter Topology
open Auto
noncomputable section
attribute [local instance] Auto._p2m_local_instance_5846efa9ac_1611
attribute [local instance] Auto._p2m_local_instance_5846efa9ac_1612
variable {n : Type*} [Fintype n] [DecidableEq n] {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
omit [DecidableEq n]

theorem Auto.integrable_re_trace_mul {M : Z → Matrix n n ℂ}
    (hM : ∀ i j, Integrable (fun z => M z i j) ν) (C : Matrix n n ℂ) :
    Integrable (fun z => ((C * M z).trace).re) ν := by sorry
