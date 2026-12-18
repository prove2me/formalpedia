-- Prove2me | Theorems.hex_7f.hex_d8.Thm_GlobalTheory_LevelSeries_not_mem_of_coprime
-- name    : GlobalTheory.LevelSeries.not_mem_of_coprime
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T00:25:52.129634+00:00
-- url     : https://prove2.me/theorems/7fd8d3ea-c3ab-5688-ad3c-38e61bc4d8dc
-- title:
--   Level Series: not mem of coprime
-- statement:
--   The Level Series construction uses the not mem of coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCentralFlipThetaTranslateHalfLevel.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCentralFlipThetaTranslateHalfLevel.lean#L28-L36

import Mathlib
import Definitions.hex_4f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFlipDet
import Definitions.hex_d6.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaKernelFockVectorEqOfFinitePointMoveStatement
import Definitions.hex_86.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCentralFlipTranslateHalfPlacesThetaPairStatement
import Definitions.hex_a1.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlipScalarMemCoefficientRingAuxiliaryLevelStatement
import Definitions.hex_dc.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlipScalarPrimePowIntegralAtLevelPlacesStatement
import Definitions.hex_bf.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HalfTranslatesLeLevelHalfTranslatesOfDvdStatement
import Definitions.hex_41.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIdempotentSumSubsetAndConjugateFlipStatement
import Definitions.hex_35.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelHalfLeConjPlaceOfNotLeStatement
import Definitions.hex_2e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCentralFlipThetaTranslateHalfLevel
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_2d.hex_b1.Thm_Formalism_L2_G_not_mem_of_coprime
import Theorems.hex_88.hex_cd.Thm_GlobalTheory_CoverHalf_not_mem_of_coprime
import Theorems.hex_1d.hex_45.Thm_GlobalTheory_HalfCompare_not_mem_of_coprime
import Theorems.hex_3d.hex_74.Thm_GlobalTheory_PosOneData_not_mem_of_coprime
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.SingleDatum GlobalTheory.CoverRead
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.LevelSeries
noncomputable section
open GlobalTheory GlobalTheory.LevelSeries
variable {D : D7}

theorem GlobalTheory.LevelSeries.not_mem_of_coprime {a b : ℕ} (h : Nat.Coprime a b) {PP : Formalism.L2.DIV.Pl D.host.E}
    (ha : ((a : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal) : ((b : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal := by sorry
