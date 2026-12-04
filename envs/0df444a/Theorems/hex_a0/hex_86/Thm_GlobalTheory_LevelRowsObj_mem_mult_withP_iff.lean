-- Prove2me | Theorems.hex_a0.hex_86.Thm_GlobalTheory_LevelRowsObj_mem_mult_withP_iff
-- name    : GlobalTheory.LevelRowsObj.mem_mult_withP_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:17:38.737477+00:00
-- url     : https://prove2.me/theorems/a08679ba-7762-50fc-b4a6-9a812ad5d9e2
-- title:
--   Level Rows Obj: mem mult with P iff
-- statement:
--   The Level Rows Obj construction uses the mem mult with P iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RowsOfLevelOnObjects.lean#L67-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RowsOfLevelOnObjects.lean#L67-L82

import Mathlib
import Definitions.hex_51.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelTypeEigenfunctionOfLiftableElement
import Definitions.hex_c1.hex_19.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TypedRowsIdempotent
import Definitions.hex_bf.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupActionPreservesPrincipalFlagMultiplic
import Definitions.hex_63.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelGroupActionIsAction
import Definitions.hex_d8.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExistStatement
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_d4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RePosOfIsMultIP
import Definitions.hex_3b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLiftModelsOn
import Definitions.hex_d3.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_LevelPb
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_43.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowsOfLevelOnObjects
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LevelRowsObj
open GlobalTheory.IndefiniteRowSideFullHecke.TypeCharacterLevelRows
variable {D : D7}
variable {V : HSp D} {β : GL (Fin V.rank) (Formalism.IndefR.Lev.EAf D)} {L : LevDat D.host.E ℂ V.rank}

theorem GlobalTheory.LevelRowsObj.mem_mult_withP_iff (hl : LiftsExist V β L) {S : D.what₂.Tau → SPar} (θ : InfFam D) (M : DSModel V S)
    (P : LevelP L.Pg L.r ℂ) (U : MMap M) :
    U ∈ Mult θ M (levS V β (withP L P)) (levChi V β (withP L P)) ↔
      U ∈ Mult θ M (levS V β (flag1L L)) (levChi V β (flag1L L)) ∧
        ∀ p : P.H, postOn M (actL V β L p.1) U = ((P.chi p : ℂˣ) : ℂ) • U := by sorry
