-- Prove2me | Theorems.hex_c4.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_mixedForms_eq_cons_46a2653acdaf
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_mixedForms_eq_cons_46a2653acdaf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:15:09.714194+00:00
-- url     : https://prove2.me/theorems/c4ec7177-073e-5d82-a26d-881be149a88d
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Replace mixed Forms eq cons 46a2653acdaf: P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Replace mixed Forms eq cons 46a265
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Replace mixed Forms eq cons 46a2653acdaf construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Replace mixed Forms eq cons 46a2653acdaf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassReplace.lean#L52-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassReplace.lean#L52-L74

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_51.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_GreenMassReplace
import Definitions.hex_2b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_EnergyStep
import Definitions.hex_a0.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
import Definitions.hex_92.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassReplaceKappa
import Definitions.hex_d4.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassReplace
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology MeasureTheory
open ReciprocityTheory.AnForm (levi levi_add_smul)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable logNormSec)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassReplace

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_mixedForms_eq_cons_46a2653acdaf {W : Type} [TopologicalSpace W] {D : ℕ} (Om : LocPot W)
    (T : Fin (D + 1) → LocPot W) (a : ℕ) (ha : a < D + 1) :
    mixedForms Om T a = Fin.cons Om (restForms Om T a) ∘ Fin.cycleRange (⟨a, ha⟩ : Fin (D + 1)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«GreenMassReplace».«mixedForms_eq_cons» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_mixedForms_eq_cons_46a2653acdaf
