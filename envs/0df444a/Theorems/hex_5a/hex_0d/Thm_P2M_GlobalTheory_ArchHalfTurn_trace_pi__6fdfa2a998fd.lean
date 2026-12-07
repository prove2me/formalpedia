-- Prove2me | Theorems.hex_5a.hex_0d.Thm_P2M_GlobalTheory_ArchHalfTurn_trace_pi__6fdfa2a998fd
-- name    : P2M_GlobalTheory_ArchHalfTurn_trace_pi__6fdfa2a998fd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:28:48.772271+00:00
-- url     : https://prove2.me/theorems/5a0d7ee4-2825-558e-be72-3a1e59355280
-- title:
--   P2 M Global Theory Arch Half Turn trace pi  6fdfa2a998fd: P2 M Global Theory Arch Half Turn trace pi  6fdfa2a998fd
-- statement:
--   The P2 M Global Theory Arch Half Turn trace pi  6fdfa2a998fd construction uses the P2 M Global Theory Arch Half Turn trace pi  6fdfa2a998fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergCharacterMinusOne.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergCharacterMinusOne.lean#L26-L32

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_ed.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergCharacterMinusOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ArchHalfTurn

theorem P2M_GlobalTheory_ArchHalfTurn_trace_pi__6fdfa2a998fd {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] [∀ i, Module.Free R (A i)]
    [∀ i, Module.Finite R (A i)] (x : ∀ i, A i) :
    Algebra.trace R _ x = ∑ i, Algebra.trace R (A i) (x i) := by sorry

alias «GlobalTheory».«ArchHalfTurn».«trace_pi'» := P2M_GlobalTheory_ArchHalfTurn_trace_pi__6fdfa2a998fd
