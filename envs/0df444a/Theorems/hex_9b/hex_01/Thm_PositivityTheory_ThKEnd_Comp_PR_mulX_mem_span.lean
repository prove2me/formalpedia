-- Prove2me | Theorems.hex_9b.hex_01.Thm_PositivityTheory_ThKEnd_Comp_PR_mulX_mem_span
-- name    : PositivityTheory.ThKEnd.Comp.PR.mulX_mem_span
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:50:06.843207+00:00
-- url     : https://prove2.me/theorems/9b011fda-c6ec-5ba7-a440-6a275ec213fc
-- title:
--   PR: mul X mem span
-- statement:
--   The PR construction uses the mul X mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/PolRange.lean#L64-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/PolRange.lean#L64-L66

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_49.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanAdeleCMPrescribedEmbeddingValue
import Definitions.hex_9c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVariableMultiplicationMemSpanHeisenbergOpera
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiTensorMvPolynomialSubmoduleEqTopOfOneMulX
import Definitions.hex_97.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHeisenbergOperatorISignatureConjApplyOne
import Definitions.hex_14.hex_71.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_PolRange
import Theorems.hex_30.hex_2c.Thm_GlobalTheory_MulVarSpan_mulX_mem_span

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

theorem PositivityTheory.ThKEnd.Comp.PR.mulX_mem_span {P Q R S : ℕ} (l : Ln P Q R S) :
    LinearMap.mulLeft ℂ (MvPolynomial.X l : Formalism.BasicNotions.TH.Pol P Q R S) ∈
      Submodule.span ℂ (Set.range (heisOp (P := P) (Q := Q) (R := R) (S := S))) := by sorry
