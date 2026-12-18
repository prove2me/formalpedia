-- Prove2me | Theorems.hex_86.hex_04.Thm_GlobalTheory_BlockPoint_EvenPow_evalF_rename
-- name    : GlobalTheory.BlockPoint.EvenPow.evalF_rename
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T00:11:36.061052+00:00
-- url     : https://prove2.me/theorems/860438fe-d772-535b-abcc-bfdd819c0aef
-- title:
--   Even Pow: eval F rename
-- statement:
--   The Even Pow construction uses the eval F rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleRegularBaseFirst.lean#L109-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleRegularBaseFirst.lean#L109-L113

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfSwap2
import Definitions.hex_3d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSumSwap
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_13.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChernFormSecondChernClass
import Definitions.hex_5a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDescendsFromGenericFibre
import Definitions.hex_0a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleSmoothRelativeDimensionStatement
import Definitions.hex_20.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchIntersectionCombinationLogNormStatement
import Definitions.hex_3b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullFirstStatement
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullSecondStatement
import Definitions.hex_39.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSumSmul
import Definitions.hex_16.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEvalFormModRelationEqStatement
import Definitions.hex_03.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormPropertiesStatement
import Definitions.hex_6c.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricFunctionalChernIntegralStatement
import Definitions.hex_ba.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleRegularBaseFirst
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BlockPoint GlobalTheory.BlockPoint.EvenPow
open MvPolynomial GlobalTheory.LineForm

theorem GlobalTheory.BlockPoint.EvenPow.evalF_rename {M : Type} [TopologicalSpace M] {n : ℕ} (A : GlobalTheory.CxForm.HolAtlas M n) {ι κ : Type} (f : ι → κ)
    (w : κ → A.Pt → GlobalTheory.CxForm.Ev n) (P : MvPolynomial ι ℝ) : evalF A w (rename f P) = evalF A (w ∘ f) P := by sorry
