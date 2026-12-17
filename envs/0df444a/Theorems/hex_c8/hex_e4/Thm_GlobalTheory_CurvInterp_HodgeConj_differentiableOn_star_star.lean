-- Prove2me | Theorems.hex_c8.hex_e4.Thm_GlobalTheory_CurvInterp_HodgeConj_differentiableOn_star_star
-- name    : GlobalTheory.CurvInterp.HodgeConj.differentiableOn_star_star
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:03:55.518487+00:00
-- url     : https://prove2.me/theorems/c8e4a661-3638-5fff-80b8-768a9ac5be5a
-- title:
--   Hodge Conj: differentiable On star star
-- statement:
--   The Hodge Conj construction uses the differentiable On star star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeLocalConjOfNotGood.lean#L17-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeLocalConjOfNotGood.lean#L17-L33

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeSmoothConj
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_70.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLocalConjOfNotGood
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
open Matrix Filter Topology Asymptotics
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CurvInterp GlobalTheory.CurvInterp.HodgeConj

theorem GlobalTheory.CurvInterp.HodgeConj.differentiableOn_star_star {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [StarAddMonoid E]
    [StarModule ℂ E] [ContinuousStar E] [NormedAddCommGroup F] [NormedSpace ℂ F] [StarAddMonoid F] [StarModule ℂ F]
    [ContinuousStar F] {f : E → F} {S T : Set E} (hf : DifferentiableOn ℂ f S) (hT : ∀ z ∈ T, star z ∈ S) :
    DifferentiableOn ℂ (fun z => star (f (star z))) T := by sorry
