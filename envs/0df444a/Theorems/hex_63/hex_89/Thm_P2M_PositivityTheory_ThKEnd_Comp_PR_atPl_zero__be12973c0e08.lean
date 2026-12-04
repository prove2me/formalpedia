-- Prove2me | Theorems.hex_63.hex_89.Thm_P2M_PositivityTheory_ThKEnd_Comp_PR_atPl_zero__be12973c0e08
-- name    : P2M_PositivityTheory_ThKEnd_Comp_PR_atPl_zero__be12973c0e08
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:12:15.881489+00:00
-- url     : https://prove2.me/theorems/6389276e-5cf2-50d8-a23d-394a4520499c
-- title:
--   P2 M Positivity Theory Th KEnd Comp PR at Pl zero  be12973c0e08: P2 M Positivity Theory Th KEnd Comp PR at Pl zero  be12973c0e08
-- statement:
--   The P2 M Positivity Theory Th KEnd Comp PR at Pl zero  be12973c0e08 construction uses the P2 M Positivity Theory Th KEnd Comp PR at Pl zero  be12973c0e08 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/PolRange.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/PolRange.lean#L28-L29

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_49.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanAdeleCMPrescribedEmbeddingValue
import Definitions.hex_9c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVariableMultiplicationMemSpanHeisenbergOpera
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiTensorMvPolynomialSubmoduleEqTopOfOneMulX
import Definitions.hex_97.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHeisenbergOperatorISignatureConjApplyOne
import Definitions.hex_14.hex_71.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_PolRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Comp PositivityTheory.ThKEnd.Comp.PR
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

theorem P2M_PositivityTheory_ThKEnd_Comp_PR_atPl_zero__be12973c0e08 (w : ι) : atPl w (0 : Module.End ℂ (V w)) = 0 := by sorry

alias «PositivityTheory».«ThKEnd».«Comp».«PR».«atPl_zero'» := P2M_PositivityTheory_ThKEnd_Comp_PR_atPl_zero__be12973c0e08
