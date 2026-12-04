-- Prove2me | Theorems.hex_97.hex_09.Thm_P2M_GlobalTheory_FunObj_Comparison__IsRed_isUnit_det_iff_8abe55aaeb7f
-- name    : P2M_GlobalTheory_FunObj_Comparison__IsRed_isUnit_det_iff_8abe55aaeb7f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:33:33.95104+00:00
-- url     : https://prove2.me/theorems/97091e24-216e-5189-af23-5a4676506d97
-- title:
--   P2 M Global Theory Fun Obj Comparison  Is Red is Unit det iff 8abe55aaeb7f: P2 M Global Theory Fun Obj Comparison  Is Red is Unit det iff 8abe55aaeb7f
-- statement:
--   The P2 M Global Theory Fun Obj Comparison  Is Red is Unit det iff 8abe55aaeb7f construction uses the P2 M Global Theory Fun Obj Comparison  Is Red is Unit det iff 8abe55aaeb7f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L272-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L272-L287

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterPrincipalSpec
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.Comparison₂
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
variable {S κ K : Type} [CommRing S] [CommRing κ] [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {φ : S →+* κ} {ψ : S →+* K}

theorem P2M_GlobalTheory_FunObj_Comparison__IsRed_isUnit_det_iff_8abe55aaeb7f (h : IsRed φ ψ) {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n S) :
    IsUnit (M.map φ).det ↔ ∃ g ∈ KO K n, g.val = M.map ψ := by sorry

alias «GlobalTheory».«FunObj».«Comparison₂».«IsRed».«isUnit_det_iff» := P2M_GlobalTheory_FunObj_Comparison__IsRed_isUnit_det_iff_8abe55aaeb7f
