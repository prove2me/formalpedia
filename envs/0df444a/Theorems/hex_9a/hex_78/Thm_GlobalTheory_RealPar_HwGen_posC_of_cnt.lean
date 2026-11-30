-- Prove2me | Theorems.hex_9a.hex_78.Thm_GlobalTheory_RealPar_HwGen_posC_of_cnt
-- name    : GlobalTheory.RealPar.HwGen.posC_of_cnt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:16:50.327771+00:00
-- url     : https://prove2.me/theorems/9a782c84-5c2a-4d7c-80f1-1d71ba14b764
-- title:
--   Hw Gen: pos C of cnt
-- statement:
--   The Hw Gen construction uses the pos C of cnt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/HighestWeightGeneratedWeightsBelow.lean#L124-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/HighestWeightGeneratedWeightsBelow.lean#L124-L130

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_IsotypicSignedParameters
import Definitions.hex_28.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsBlockOrd
import Definitions.hex_46.hex_40.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HighestWeightGeneratedWeightsBelow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.RealPar Matrix MeasureTheory
open scoped TensorProduct
open GlobalTheory GlobalTheory.RealPar GlobalTheory.RealPar.HwGen
variable {p q : ℕ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.RealPar.HwGen.posC_of_cnt (l : List (PosRoot p q)) (a b : Ix p q) (h : cnt l a b ≠ 0) : posC a b := by sorry
