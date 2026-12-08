-- Prove2me | Theorems.hex_a1.hex_0b.Thm_GlobalTheory_TriMove_transport_bottom
-- name    : GlobalTheory.TriMove.transport_bottom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T00:50:11.03488+00:00
-- url     : https://prove2.me/theorems/a10b35ef-708f-5380-bf7e-8c31b6e2f9d3
-- title:
--   Tri Move: transport bottom
-- statement:
--   The Tri Move construction uses the transport bottom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteBottomStageTransportSameConstants.lean#L32-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteBottomStageTransportSameConstants.lean#L32-L66

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegIdxOfIsStd
import Definitions.hex_6a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomMapApply
import Definitions.hex_fc.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsometryPosDefHermitianSameRankStatement
import Definitions.hex_d7.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryMovedRiggingIsStatement
import Definitions.hex_b4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilDatumSignedHomPairTransportIsometriesStatement
import Definitions.hex_ed.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOrientedVacuumIsometryMovedLatticesStatement
import Definitions.hex_a3.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaAtIdempotentHermitianHomIsometryTransport
import Definitions.hex_84.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairFirstMemberHalfIsometryMoved
import Definitions.hex_e7.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairSecondMemberHalfIsometryMoved
import Definitions.hex_8b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarFundamentalDomainMapIsometryConj
import Definitions.hex_a0.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPureTensorIsometryMovedOrthonormal
import Definitions.hex_89.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConstSeesawTripleTransportIsometriesStatement
import Definitions.hex_52.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomStageTransportSameConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open Formalism.DivisionValues (vw)
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.CMVal (IsHeckeL)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.SqTop
open GlobalTheory.ConstRatio (NegIdx Factor)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.TriMove

theorem GlobalTheory.TriMove.transport_bottom : ∀ {D : D7} {T : Type} {Lc : LevCh D T} {sc : GlobalTheory.ChiGrid.Consts} {G : GridData Lc sc} (W : G.Weil) (i j : Fin D.R.m) {A A' WW B B' WW₁ : HSp D} (X : Tri T A A' WW) (Y : Tri T B B' WW₁),
  IsBottomTri W i j X → GlobalTheory.SqTower.IsStageC W i j 0 0 Y →
  ∃ Y' : Tri T A A' WW, GlobalTheory.SqTower.IsStageC W i j 0 0 Y' ∧ ∀ c : T → ℂ, Y.IsConst W.ψ W.θ c → Y'.IsConst W.ψ W.θ c := by sorry
