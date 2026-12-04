-- Prove2me | Theorems.hex_8c.hex_4b.Thm_P2M_Formalism_IndefR_CxPass_LevelOperators_actMat_coord__9348375a0272
-- name    : P2M_Formalism_IndefR_CxPass_LevelOperators_actMat_coord__9348375a0272
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:25:57.597402+00:00
-- url     : https://prove2.me/theorems/8c4b0554-0f97-556a-a879-5ee20c3ca3e0
-- title:
--   P2 M Formalism Indef R Cx Pass Level Operators act Mat coord  9348375a0272: P2 M Formalism Indef R Cx Pass Level Operators act Mat coord  9348375a0272
-- statement:
--   The P2 M Formalism Indef R Cx Pass Level Operators act Mat coord  9348375a0272 construction uses the P2 M Formalism Indef R Cx Pass Level Operators act Mat coord  9348375a0272 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LiftGoodPartComplexEqRange.lean#L424-L432
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LiftGoodPartComplexEqRange.lean#L424-L432

import Mathlib
import Definitions.hex_dc.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartOfDefinite
import Definitions.hex_5d.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPass
import Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_89.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfRangeAdjoint
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_21.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open Formalism.IndefR.CxPass.LevelOperators
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  (B : BlockDat K G Pl0)

theorem P2M_Formalism_IndefR_CxPass_LevelOperators_actMat_coord__9348375a0272 (g : G) (w : Fin B.S.dim → K) :
    (B.S.actMat B.r g).mulVec w = B.S.basis.equivFun (B.r g (B.S.basis.equivFun.symm w)) := by sorry

alias «Formalism».«IndefR».«CxPass».«LevelOperators».«actMat_coord'» := P2M_Formalism_IndefR_CxPass_LevelOperators_actMat_coord__9348375a0272
