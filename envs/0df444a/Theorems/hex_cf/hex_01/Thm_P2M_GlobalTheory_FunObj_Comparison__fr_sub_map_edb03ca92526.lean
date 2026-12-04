-- Prove2me | Theorems.hex_cf.hex_01.Thm_P2M_GlobalTheory_FunObj_Comparison__fr_sub_map_edb03ca92526
-- name    : P2M_GlobalTheory_FunObj_Comparison__fr_sub_map_edb03ca92526
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:03:07.917487+00:00
-- url     : https://prove2.me/theorems/cf01f988-b64c-5122-bc49-13dd19d6b72e
-- title:
--   P2 M Global Theory Fun Obj Comparison  fr sub map edb03ca92526: P2 M Global Theory Fun Obj Comparison  fr sub map edb03ca92526
-- statement:
--   The P2 M Global Theory Fun Obj Comparison  fr sub map edb03ca92526 construction uses the P2 M Global Theory Fun Obj Comparison  fr sub map edb03ca92526 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L108-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L108-L111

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

theorem P2M_GlobalTheory_FunObj_Comparison__fr_sub_map_edb03ca92526 {A E : Type} [CommRing A] [CommRing E] {m n : ℕ} (β' : GL (Fin m) A) (β : GL (Fin n) A) (f : E →+* A)
    (x : Matrix (Fin m) (Fin n) A) (y y' : Matrix (Fin m) (Fin n) E) (i : Fin m) (j : Fin n) :
    fr β' β (x - y.map f) i j = fr β' β (x - y'.map f) i j + fr β' β ((y' - y).map f) i j := by sorry

alias «GlobalTheory».«FunObj».«Comparison₂».«fr_sub_map» := P2M_GlobalTheory_FunObj_Comparison__fr_sub_map_edb03ca92526
