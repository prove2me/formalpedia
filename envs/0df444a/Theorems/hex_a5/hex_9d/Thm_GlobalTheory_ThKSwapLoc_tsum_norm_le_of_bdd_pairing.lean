-- Prove2me | Theorems.hex_a5.hex_9d.Thm_GlobalTheory_ThKSwapLoc_tsum_norm_le_of_bdd_pairing
-- name    : GlobalTheory.ThKSwapLoc.tsum_norm_le_of_bdd_pairing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:16:27.171582+00:00
-- url     : https://prove2.me/theorems/a59de324-58ba-5e13-a82a-156fa4bcf797
-- title:
--   Th KSwap Loc: tsum norm le of bdd pairing
-- statement:
--   The Th KSwap Loc construction uses the tsum norm le of bdd pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneEvaluationRepresentation.lean#L20-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneEvaluationRepresentation.lean#L20-L77

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_bc.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationGoodModelStatement
import Definitions.hex_93.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneEvaluationRepresentation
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ThKSwapLoc
open scoped ENNReal

theorem GlobalTheory.ThKSwapLoc.tsum_norm_le_of_bdd_pairing : ∀ {ι K : Type} (x : K → ι → ℂ), (∀ u, Summable fun i => ‖x u i‖) →
    (∀ c : ι → ℂ, (∃ b : ℝ, ∀ i, ‖c i‖ ≤ b) → ∃ C : ℝ, ∀ u, ‖∑' i, c i * x u i‖ ≤ C) →
    ∃ C : ℝ, ∀ u, ∑' i, ‖x u i‖ ≤ C := by sorry
