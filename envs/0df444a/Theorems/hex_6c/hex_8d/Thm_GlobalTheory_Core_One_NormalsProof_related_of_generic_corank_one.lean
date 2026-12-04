-- Prove2me | Theorems.hex_6c.hex_8d.Thm_GlobalTheory_Core_One_NormalsProof_related_of_generic_corank_one
-- name    : GlobalTheory.Core.One.NormalsProof.related_of_generic_corank_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:15:47.629188+00:00
-- url     : https://prove2.me/theorems/6c8d28d5-269a-5a0b-bdca-b0a3050f1439
-- title:
--   Normals Proof: related of generic corank one
-- statement:
--   The Normals Proof construction uses the related of generic corank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsPointOfGenericCorankOne.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsPointOfGenericCorankOne.lean#L38-L43

import Mathlib
import Definitions.hex_09.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CorankOneIsEquivalenceOnRow
import Definitions.hex_07.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqNml
import Definitions.hex_8f.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPointOfGenericCorankOne
import Theorems.hex_4f.hex_8a.Thm_Formalism_L2_SG_Pf_Tau_t0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic
  Formalism.L2.SG.TermLoc Formalism.L2.SG.NGLocModel Formalism.L2.SG.Pf.MainEqCut Formalism.L2.SG.Pf.MainEqSteps Formalism.L2.SG.Pf.MainEqAna
  Formalism.L2.SG.Pf.MainEqLoc Formalism.L2.SG.Pf.MainEqFam GlobalTheory.SnFam GlobalTheory.Core.One
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.One GlobalTheory.Core.One.NormalsProof
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.NGCut.NormalVectorPairings Formalism.L2.SG.Pf.MainEqNml
variable {D : D7} {X : HidaSetting D} (Y : Full X) (u : D.what₂.Word)
variable {Y u}

theorem GlobalTheory.Core.One.NormalsProof.related_of_generic_corank_one (hE : CorankOneIsEquivalenceOnRow) (hT : ConcTie X Y) {c : Set (TauC Y u u)} {γ : PN.Pts D.host.E D.R.rS}
    {t0 t : TauC Y u u} (h0 : IsGenericCorankOneTerm Y u c γ t0) (h : IsGenericCorankOneTerm Y u c γ t) : RelC Y u u t0 t := by sorry
