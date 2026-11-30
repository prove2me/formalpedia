-- Prove2me | Theorems.hex_b3.hex_33.Thm_P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_eval_phiPoly_iff_425261674644
-- name    : P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_eval_phiPoly_iff_425261674644
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:36:18.013276+00:00
-- url     : https://prove2.me/theorems/b3333091-98bf-518f-aba0-01311329b455
-- title:
--   P2 M Ground Theory Heights  Heights Tube Deep Area Count eval phi Poly iff 425261674644: P2 M Ground Theory Heights  Heights Tube Deep Area Count eval phi Poly iff 425261674644
-- statement:
--   The P2 M Ground Theory Heights  Heights Tube Deep Area Count eval phi Poly iff 425261674644 construction uses the P2 M Ground Theory Heights  Heights Tube Deep Area Count eval phi Poly iff 425261674644 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PTubeDeepAreaCount.lean#L72-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PTubeDeepAreaCount.lean#L72-L79

import Mathlib
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_74.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StTubeDeepAreaCount
import Definitions.hex_de.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StIsolatedPointsCount
import Definitions.hex_51.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetAreaCompare
import Definitions.hex_2a.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaMultiplicityWeight
import Definitions.hex_68.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PTubeDeepAreaCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.TubeDeepAreaCount
variable {n d : ℕ}

theorem P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_eval_phiPoly_iff_425261674644 (A : Matrix (Fin (d + 1)) (Fin n) ℂ) (P : MvPolynomial (Fin (d + 1)) ℂ)
    (I : Fin d → Fin n) (x : Fin n → ℂ) (z : Fin (d + 1) → ℂ) :
    (∀ k, eval x (phiPoly A P I k) = z k) ↔ vecCons (eval (A *ᵥ x) P) (fun i => x (I i)) = z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TubeDeepAreaCount».«eval_phiPoly_iff» := P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_eval_phiPoly_iff_425261674644
