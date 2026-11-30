-- Prove2me | Theorems.hex_4e.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Targets_ProjRegularClosureOpen_analyticAt_projDet_8897a25a820a
-- name    : P2M_GroundTheory_Heights__Heights_Targets_ProjRegularClosureOpen_analyticAt_projDet_8897a25a820a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T13:32:16.616481+00:00
-- url     : https://prove2.me/theorems/4e8abe0d-1716-5ba6-bcd4-f8ab83091686
-- title:
--   P2 M Ground Theory Heights  Heights Targets Proj Regular Closure Open analytic At proj Det 8897a25a820a: P2 M Ground Theory Heights  Heights Targets Proj Regular Closure Open analytic At proj Det 8897
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Proj Regular Closure Open analytic At proj Det 8897a25a820a construction uses the P2 M Ground Theory Heights  Heights Targets Proj Regular Closure Open analytic At proj Det 8897a25a820a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PProjRegularClosureOpen.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PProjRegularClosureOpen.lean#L19-L29

import Mathlib
import Definitions.hex_e1.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PProjRegular
import Definitions.hex_77.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsProjRegularClosureOpen
import Definitions.hex_b5.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PProjRegularClosureOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M
open GroundTheory.Heights₂.Heights.Targets.ProjRegularClosureOpen

theorem P2M_GroundTheory_Heights__Heights_Targets_ProjRegularClosureOpen_analyticAt_projDet_8897a25a820a {n : ℕ} {F : (Fin n → ℂ) → Fin (n + 1) → ℂ} {u : Fin n → ℂ}
    (hF : AnalyticAt ℂ F u) : AnalyticAt ℂ (fun v => F v 0 * (projNumMat F v).det) u := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«ProjRegularClosureOpen».«analyticAt_projDet» := P2M_GroundTheory_Heights__Heights_Targets_ProjRegularClosureOpen_analyticAt_projDet_8897a25a820a
