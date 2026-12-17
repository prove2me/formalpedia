-- Prove2me | Theorems.hex_4a.hex_ad.Thm_GlobalTheory_FlipRun_passesThrough_of_canFlip
-- name    : GlobalTheory.FlipRun.passesThrough_of_canFlip
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:52:12.38302+00:00
-- url     : https://prove2.me/theorems/4aad2d20-9235-5a93-94ec-5a57d228ee81
-- title:
--   Flip Run: passes Through of can Flip
-- statement:
--   The Flip Run construction uses the passes Through of can Flip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FlipOfWeilConvergenceAndTheta.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FlipOfWeilConvergenceAndTheta.lean#L29-L35

import Mathlib
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_StepUnfold
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeSndRel
import Definitions.hex_0d.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionCommutesOnGridStatement
import Definitions.hex_e1.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspidalFlipOnVolumesStatement
import Definitions.hex_f5.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspidalListedTopFormsStatement
import Definitions.hex_28.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GivenPathRepresentationFiniteStatement
import Definitions.hex_59.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalFlipStageIsTensorPlaceDepthStatement
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridSquareFlipSmallRouteEqInvSmulBigRouteStatement
import Definitions.hex_35.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridPathCutAtSquareSwapRouteStatement
import Definitions.hex_4f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GivenOppositeGridPathsAndDeterminedByEdgesStatement
import Definitions.hex_80.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlippedFiniteTensorOfRepresentingOppositePathStatement
import Definitions.hex_d8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlipOfWeilConvergenceAndTheta
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.FlipRun
variable {D : D7} {T : Type}

theorem GlobalTheory.FlipRun.passesThrough_of_canFlip {x : ℕ × ℕ} {r : List (ℕ × ℕ)} :
    ∀ (l : List (ℕ × ℕ)) (γ : List GlobalTheory.SplitFlip.Edge), GlobalTheory.SplitFlip.CanFlip γ (l ++ x :: r) →
      GlobalTheory.SplitFlip.PassesThrough x.1 x.2 (l.foldl (fun γ y => GlobalTheory.SplitFlip.flipPath y.1 y.2 γ) γ)
  := by sorry
