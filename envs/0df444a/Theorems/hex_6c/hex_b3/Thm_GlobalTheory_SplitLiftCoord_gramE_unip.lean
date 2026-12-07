-- Prove2me | Theorems.hex_6c.hex_b3.Thm_GlobalTheory_SplitLiftCoord_gramE_unip
-- name    : GlobalTheory.SplitLiftCoord.gramE_unip
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:49:02.660672+00:00
-- url     : https://prove2.me/theorems/6cb3d374-3297-51de-b35f-97bf153b64ae
-- title:
--   Split Lift Coord: gram E unip
-- statement:
--   The Split Lift Coord construction uses the gram E unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlaneGramRestriction.lean#L40-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlaneGramRestriction.lean#L40-L60

import Mathlib
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_9d.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetOfCartan
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaDescentIdentity
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_e6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneGramRestriction
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks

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

theorem GlobalTheory.SplitLiftCoord.gramE_unip {J₁ J₁' : Matrix M M K} (h : J₁ * J₁' = 1) {η η' : K} (hη : η' * η = 1)
    (X : Matrix (Fin 1) (M ⊕ Fin 1) K) (Y : Matrix M (Fin 1) K) :
    ∃ (X' : Matrix (Fin 1) (M ⊕ Fin 1) K) (Y' : Matrix M (Fin 1) K),
      (fromBlocks 1 X 0 (fromBlocks 1 Y 0 1))ᵀ * gramE J₁ η * fromBlocks 1 X' 0 (fromBlocks 1 Y' 0 1) = gramE J₁ η := by sorry
