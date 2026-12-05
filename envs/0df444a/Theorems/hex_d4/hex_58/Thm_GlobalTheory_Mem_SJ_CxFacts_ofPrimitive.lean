-- Prove2me | Theorems.hex_d4.hex_58.Thm_GlobalTheory_Mem_SJ_CxFacts_ofPrimitive
-- name    : GlobalTheory.Mem.SJ.CxFacts.ofPrimitive
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:14:57.559759+00:00
-- url     : https://prove2.me/theorems/d4580a15-6caa-5e3b-b8da-9259ad1e3c58
-- title:
--   Cx Facts: of Primitive
-- statement:
--   The Cx Facts construction uses the of Primitive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GoodPartHasComplexCoordinates.lean#L478-L488
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GoodPartHasComplexCoordinates.lean#L478-L488

import Mathlib
import Definitions.hex_92.hex_c5.Def_Formalism_LocalToGlobal_IndefiniteReal_PartsOrth
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_14.hex_4d.Def_Formalism_LocalToGlobal_IndefiniteReal_IsometricPeriodsOfHypotheses
import Definitions.hex_dc.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartOfDefinite
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_c4.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeOpEqSpanOfFormsTie
import Definitions.hex_6d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeGoodProjectorEqRangeGoodCoordinates
import Definitions.hex_b6.hex_26.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodPartHasComplexCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SJ
open Formalism.BasicNotions Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.IndefR.Links NumberField
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {Bs : DefBase D.what₂.LL} {A : DefAmb Bs}
variable {X : CxData A} {fc : DefSub A → DefFace Bs} {s : Bool}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} (F : Face D A)
variable (X : CxData A.fam.amb) {n : ℕ}

theorem GlobalTheory.Mem.SJ.CxFacts.ofPrimitive (hOk : A.fam.Ok n) (hsep : A.fam.TypesSep) (hst : X.zs.Stable) (hin : X.zs.InBlock)
    (hpos : X.H4pos) (hn : NPTie X F.P0 F.P1) (hJ : X.JIsoR (cvOf A F.P0 F.ψ0 F.P1 F.ψ1))
    (hR : X.RatLev F.cr (cvOf A F.P0 F.ψ0 F.P1 F.ψ1) true) (hDn : X.DnLev (cvOf A F.P0 F.ψ0 F.P1 F.ψ1) true)
    (hUp : X.UpLev (cvOf A F.P0 F.ψ0 F.P1 F.ψ1) true) (hB : X.ThmBop true) (hP : X.PartsE true) :
    CxFacts X F.cr (goodSubspaceCoordinateMap F X.zs) := by sorry
