-- Prove2me | Theorems.hex_c6.hex_3a.Thm_P2M_GlobalTheory_ArchHalfTurn_leftMulMatrix_pi__8b6ee303a0df
-- name    : P2M_GlobalTheory_ArchHalfTurn_leftMulMatrix_pi__8b6ee303a0df
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:27:57.399318+00:00
-- url     : https://prove2.me/theorems/c63a9f16-d75d-5d68-aa46-943a9b8948eb
-- title:
--   P2 M Global Theory Arch Half Turn left Mul Matrix pi  8b6ee303a0df: P2 M Global Theory Arch Half Turn left Mul Matrix pi  8b6ee303a0df
-- statement:
--   The P2 M Global Theory Arch Half Turn left Mul Matrix pi  8b6ee303a0df construction uses the P2 M Global Theory Arch Half Turn left Mul Matrix pi  8b6ee303a0df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergCharacterMinusOne.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergCharacterMinusOne.lean#L14-L24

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

theorem P2M_GlobalTheory_ArchHalfTurn_leftMulMatrix_pi__8b6ee303a0df {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (b : ∀ i, Module.Basis (κ i) R (A i)) (x : ∀ i, A i) :
    Algebra.leftMulMatrix (Pi.basis b) x =
      Matrix.blockDiagonal' fun i => Algebra.leftMulMatrix (b i) (x i) := by sorry

alias «GlobalTheory».«ArchHalfTurn».«leftMulMatrix_pi'» := P2M_GlobalTheory_ArchHalfTurn_leftMulMatrix_pi__8b6ee303a0df
