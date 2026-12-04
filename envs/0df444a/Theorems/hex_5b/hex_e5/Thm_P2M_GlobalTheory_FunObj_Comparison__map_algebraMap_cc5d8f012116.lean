-- Prove2me | Theorems.hex_5b.hex_e5.Thm_P2M_GlobalTheory_FunObj_Comparison__map_algebraMap_cc5d8f012116
-- name    : P2M_GlobalTheory_FunObj_Comparison__map_algebraMap_cc5d8f012116
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:41:14.304274+00:00
-- url     : https://prove2.me/theorems/5be57c12-b2f0-568d-bb01-c4640629d71c
-- title:
--   P2 M Global Theory Fun Obj Comparison  map algebra Map cc5d8f012116: P2 M Global Theory Fun Obj Comparison  map algebra Map cc5d8f012116
-- statement:
--   The P2 M Global Theory Fun Obj Comparison  map algebra Map cc5d8f012116 construction uses the P2 M Global Theory Fun Obj Comparison  map algebra Map cc5d8f012116 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L199-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L199-L201

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterPrincipalSpec
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap


set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.Comparison₂
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
variable {G : GridData L sc} (B : Frames G) (t : T) (w : Pl D.host.E)

theorem P2M_GlobalTheory_FunObj_Comparison__map_algebraMap_cc5d8f012116 {m n : ℕ} (y : Matrix (Fin m) (Fin n) D.host.E) :
    y.map (algebraMap D.host.E (Kw w)) = (y.map (eToEAf D)).map (cpt (D := D) w) := by sorry

alias «GlobalTheory».«FunObj».«Comparison₂».«map_algebraMap» := P2M_GlobalTheory_FunObj_Comparison__map_algebraMap_cc5d8f012116
