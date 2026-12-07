-- Prove2me | Theorems.hex_8c.hex_42.Thm_GlobalTheory_SplitLiftCoord_gramE_levi
-- name    : GlobalTheory.SplitLiftCoord.gramE_levi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:48:39.418905+00:00
-- url     : https://prove2.me/theorems/8c42faff-f2a1-52de-b355-f5aff37dd18c
-- title:
--   Split Lift Coord: gram E levi
-- statement:
--   The Split Lift Coord construction uses the gram E levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlaneGramRestriction.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlaneGramRestriction.lean#L32-L38

import Mathlib
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_9d.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetOfCartan
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaDescentIdentity
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_e6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneGramRestriction
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
noncomputable section
open GlobalTheory GlobalTheory.SplitLiftCoord
open Matrix
variable {K : Type} [CommRing K] {M : Type} [Fintype M] [DecidableEq M]
omit [DecidableEq M]

theorem GlobalTheory.SplitLiftCoord.gramE_levi {J₁ g g' : Matrix M M K} (h : gᵀ * J₁ * g' = J₁) (η : K) (x y : Kˣ) :
    (fromBlocks (of fun _ _ => (x : K)) 0 0 (fromBlocks g 0 0 (of fun _ _ => (y : K))))ᵀ * gramE J₁ η *
      fromBlocks (of fun _ _ => ((y⁻¹ : Kˣ) : K)) 0 0 (fromBlocks g' 0 0 (of fun _ _ => ((x⁻¹ : Kˣ) : K))) = gramE J₁ η := by sorry
