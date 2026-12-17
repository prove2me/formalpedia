-- Prove2me | Theorems.hex_d9.hex_a9.Thm_GlobalTheory_SubQuotCurv_chernOne_add
-- name    : GlobalTheory.SubQuotCurv.chernOne_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:40:52.256475+00:00
-- url     : https://prove2.me/theorems/d9a9259b-b4c6-55e9-bb0f-83709f96baeb
-- title:
--   Sub Quot Curv: chern One add
-- statement:
--   The Sub Quot Curv construction uses the chern One add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubquotientCurvatureStatement.lean#L121-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubquotientCurvatureStatement.lean#L121-L127

import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionBlocksHermitianFrameStatement
import Definitions.hex_16.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubbundleCurvatureFormulaStatement
import Definitions.hex_73.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientBundleCurvatureFormulaStatement
import Definitions.hex_2d.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingTorsionPointsStatement
import Definitions.hex_6c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureQuotientSubBlockStatement
import Definitions.hex_d2.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarExtensionFormZeroStatement
import Definitions.hex_17.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovDelHolExtensionZeroStatement
import Definitions.hex_69.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcExtensionTraceChernFormsStatement
import Definitions.hex_99.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtTraceNonnegOfPosFrameStatement
import Definitions.hex_34.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtTraceWedgeSelfEqZeroStatement
import Definitions.hex_91.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubBundleCurvatureRankOneStatement
import Definitions.hex_ed.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTwoDdcExtTraceStatement
import Definitions.hex_69.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubquotientCurvatureStatement
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology
open scoped ComplexOrder ContDiff
open GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms
noncomputable section
open GlobalTheory GlobalTheory.SubQuotCurv
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]
  {U : Set V} {H : V → Matrix (m ⊕ l) (m ⊕ l) ℂ} {z : V}

theorem GlobalTheory.SubQuotCurv.chernOne_add (h : IsHermFrame U H) (hs : ∀ x ∈ U, IsUnit (subGram (H x)).det)
    (hz : z ∈ U) (ξ η : V) :
    chernOne H z ξ η = chernOne (gramS H) z ξ η + chernOne (gramQ H) z ξ η := by sorry
