-- Prove2me | Theorems.hex_8d.hex_47.Thm_GlobalTheory_RealPar_HwGen_drop_cons
-- name    : GlobalTheory.RealPar.HwGen.drop_cons
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:28:42.757057+00:00
-- url     : https://prove2.me/theorems/8d47848a-1ddb-5970-96ea-9a411d09a203
-- title:
--   Hw Gen: drop cons
-- statement:
--   The Hw Gen construction uses the drop cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/HighestWeightGeneratedWeightsBelow.lean#L135-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/HighestWeightGeneratedWeightsBelow.lean#L135-L144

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

theorem GlobalTheory.RealPar.HwGen.drop_cons (r : PosRoot p q) (l : List (PosRoot p q)) (x : Ix p q) :
    drop (r :: l) x = drop l x + ((if x = r.1.1 then 1 else 0) - (if x = r.1.2 then 1 else 0)) := by sorry
