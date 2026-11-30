-- Prove2me | Theorems.hex_78.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSymMeasure_continuous_evalQ_d8daaaab627c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSymMeasure_continuous_evalQ_d8daaaab627c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:25:22.357652+00:00
-- url     : https://prove2.me/theorems/78e0a8cc-d0c7-5164-a642-efe5a29b7b47
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sym Measure continuous eval Q d8daaaab627c: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sym Measure continuous eval Q d8daaaab
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sym Measure continuous eval Q d8daaaab627c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sym Measure continuous eval Q d8daaaab627c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResChiSymMeasure.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResChiSymMeasure.lean#L37-L39

import Mathlib
import Definitions.hex_06.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MeasurableResPtHsmProjLine
import Definitions.hex_06.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiSymMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory
open scoped ComplexConjugate
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResChiSymMeasure
variable {κ : Type} [Fintype κ]
omit [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSymMeasure_continuous_evalQ_d8daaaab627c (b : MvPolynomial (Ix κ) ℚ) :
    Continuous fun z : Ix κ → ℂ => eval z (map (algebraMap ℚ ℂ) b) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResChiSymMeasure».«continuous_evalQ» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSymMeasure_continuous_evalQ_d8daaaab627c
