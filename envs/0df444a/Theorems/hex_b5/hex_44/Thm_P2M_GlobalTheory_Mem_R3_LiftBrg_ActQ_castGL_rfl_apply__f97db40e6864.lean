-- Prove2me | Theorems.hex_b5.hex_44.Thm_P2M_GlobalTheory_Mem_R3_LiftBrg_ActQ_castGL_rfl_apply__f97db40e6864
-- name    : P2M_GlobalTheory_Mem_R3_LiftBrg_ActQ_castGL_rfl_apply__f97db40e6864
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:54.168696+00:00
-- url     : https://prove2.me/theorems/b5440452-a8d8-5179-b7ba-0f5459d14966
-- title:
--   P2 M Global Theory Mem R3 Lift Brg Act Q cast GL rfl apply  f97db40e6864: P2 M Global Theory Mem R3 Lift Brg Act Q cast GL rfl apply  f97db40e6864
-- statement:
--   The P2 M Global Theory Mem R3 Lift Brg Act Q cast GL rfl apply  f97db40e6864 construction uses the P2 M Global Theory Mem R3 Lift Brg Act Q cast GL rfl apply  f97db40e6864 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ReductionConjFrameEqCastReductionAtLevelPrime.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ReductionConjFrameEqCastReductionAtLevelPrime.lean#L16-L19

import Mathlib
import Definitions.hex_4a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemParLevOfQ
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_24.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReductionConjFrameEqCastReductionAtLevelPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.LiftBrg GlobalTheory.Mem.R3.LiftBrg.ActQ

theorem P2M_GlobalTheory_Mem_R3_LiftBrg_ActQ_castGL_rfl_apply__f97db40e6864 {R : Type} [CommRing R] {m : ℕ} (x : GL (Fin m) R) : castGL (rfl : m = m) x = x := by sorry

alias «GlobalTheory».«Mem».«R3».«LiftBrg».«ActQ».«castGL_rfl_apply'» := P2M_GlobalTheory_Mem_R3_LiftBrg_ActQ_castGL_rfl_apply__f97db40e6864
