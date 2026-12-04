-- Prove2me | Theorems.hex_be.hex_a5.Thm_P2M_GlobalTheory_FunObj_Comparison__diagonalBlock_det_blockTriangular_0fe9cbded57c
-- name    : P2M_GlobalTheory_FunObj_Comparison__diagonalBlock_det_blockTriangular_0fe9cbded57c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:40:10.096587+00:00
-- url     : https://prove2.me/theorems/bea5f3b0-b26d-5f5c-a102-567fa3765045
-- title:
--   P2 M Global Theory Fun Obj Comparison  diagonal Block det block Triangular 0fe9cbded57c: P2 M Global Theory Fun Obj Comparison  diagonal Block det block Triangular 0fe9cbded57c
-- statement:
--   The P2 M Global Theory Fun Obj Comparison  diagonal Block det block Triangular 0fe9cbded57c construction uses the P2 M Global Theory Fun Obj Comparison  diagonal Block det block Triangular 0fe9cbded57c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L371-L381
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L371-L381

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterPrincipalSpec
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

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
variable {r t : ℕ}
variable {j j' a b : ℕ} {ea : Ix (Fin r) (Fin t) j ≃ Fin a} {eb : Ix (Fin r) (Fin t) j' ≃ Fin b}
variable {eb : Ix (Fin r) (Fin t) (j + 1) ≃ Fin b}

theorem P2M_GlobalTheory_FunObj_Comparison__diagonalBlock_det_blockTriangular_0fe9cbded57c (ha : IsIx ea) {g : GL (Fin a) κ} (hg : g ∈ blockTri (blkOf r t)) (c : Fin j) :
    (dBlk (blkOf r t) (c.val + 1) g : κ) = (Ix.diagonalBlockOfMatrix (g.val.submatrix ea ea) c).det := by sorry

alias «GlobalTheory».«FunObj».«Comparison₂».«diagonalBlock_det_blockTriangular» := P2M_GlobalTheory_FunObj_Comparison__diagonalBlock_det_blockTriangular_0fe9cbded57c
