-- Prove2me | Theorems.hex_9c.hex_97.Thm_P2M_GlobalTheory_FunObj_Comparison__stepFn_of_mem_Pg_70a4a3902c7a
-- name    : P2M_GlobalTheory_FunObj_Comparison__stepFn_of_mem_Pg_70a4a3902c7a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:32:05.670575+00:00
-- url     : https://prove2.me/theorems/9c971e1c-4a46-532a-a753-f0e8981a7222
-- title:
--   P2 M Global Theory Fun Obj Comparison  step Fn of mem Pg 70a4a3902c7a: P2 M Global Theory Fun Obj Comparison  step Fn of mem Pg 70a4a3902c7a
-- statement:
--   The P2 M Global Theory Fun Obj Comparison  step Fn of mem Pg 70a4a3902c7a construction uses the P2 M Global Theory Fun Obj Comparison  step Fn of mem Pg 70a4a3902c7a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L546-L547
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L546-L547

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterPrincipalSpec
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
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
variable (G : GridData L sc) (t : T) (w : Pl D.host.E)

theorem P2M_GlobalTheory_FunObj_Comparison__stepFn_of_mem_Pg_70a4a3902c7a (hw : w ∈ L.Pg) (j : ℕ) : stepFn L t w j = (TypeDatum.principal (Kw w) (Fin D.R.r)).iterPhi
    (Fin D.R.t) (fun c => ((muBase L c).loc w)⁻¹) (isTame_muBase w) j := by sorry

alias «GlobalTheory».«FunObj».«Comparison₂».«stepFn_of_mem_Pg» := P2M_GlobalTheory_FunObj_Comparison__stepFn_of_mem_Pg_70a4a3902c7a
