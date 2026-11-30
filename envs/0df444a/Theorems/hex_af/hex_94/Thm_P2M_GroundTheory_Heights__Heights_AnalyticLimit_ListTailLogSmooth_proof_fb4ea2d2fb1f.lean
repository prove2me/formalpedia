-- Prove2me | Theorems.hex_af.hex_94.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ListTailLogSmooth_proof_fb4ea2d2fb1f
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_ListTailLogSmooth_proof_fb4ea2d2fb1f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:48:27.576302+00:00
-- url     : https://prove2.me/theorems/af94c134-641c-420c-ad34-0c55b144e665
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit List Tail Log Smooth proof fb4ea2d2fb1f: P2 M Ground Theory Heights  Heights Analytic Limit List Tail Log Smooth proof fb4ea2d2fb1f
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit List Tail Log Smooth proof fb4ea2d2fb1f construction uses the P2 M Ground Theory Heights  Heights Analytic Limit List Tail Log Smooth proof fb4ea2d2fb1f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PListTailLogSmooth.lean#L153-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PListTailLogSmooth.lean#L153-L174

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_bc.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListTailLog
import Definitions.hex_b8.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListTailLogSmooth
import Definitions.hex_a0.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
import Definitions.hex_95.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PListTailLogSmooth
import Theorems.hex_92.hex_76.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LinearWeights_proof_f4b36411ee7f
import Theorems.hex_ea.hex_19.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_proof_6ba6312758e1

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
open MeasureTheory Filter Topology Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable)
open ReciprocityTheory.AnForm.A (coordDiv)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_ListTailLogSmooth_proof_fb4ea2d2fb1f (h : ListTailLog.Statement) : ListTailLogSmooth.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«ListTailLogSmooth».«proof» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_ListTailLogSmooth_proof_fb4ea2d2fb1f
