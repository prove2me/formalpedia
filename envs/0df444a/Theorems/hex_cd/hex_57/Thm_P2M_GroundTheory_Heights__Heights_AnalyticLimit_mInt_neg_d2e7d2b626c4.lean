-- Prove2me | Theorems.hex_cd.hex_57.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_mInt_neg_d2e7d2b626c4
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_mInt_neg_d2e7d2b626c4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:17:01.391693+00:00
-- url     : https://prove2.me/theorems/cd578c96-6f64-56d2-8a20-c65bd9c35087
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit m Int neg d2e7d2b626c4: P2 M Ground Theory Heights  Heights Analytic Limit m Int neg d2e7d2b626c4
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit m Int neg d2e7d2b626c4 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit m Int neg d2e7d2b626c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/EnergyStep.lean#L63-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/EnergyStep.lean#L63-L68

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_2b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_EnergyStep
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
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.M
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_mInt_neg_d2e7d2b626c4 {n : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas n X) (Φ : Fin n → LocPot X) (hΦ : ∀ i, IsPotential A (Φ i)) (g : X → ℝ)
    (hg : MIntegrable A Φ g) : mInt A Φ (fun x => -g x) = -mInt A Φ g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«mInt_neg» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_mInt_neg_d2e7d2b626c4
