-- Prove2me | Theorems.hex_c2.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_hasDerivAt_coordScale_a3ff18fdf963
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_hasDerivAt_coordScale_a3ff18fdf963
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:16:22.885135+00:00
-- url     : https://prove2.me/theorems/c2ed1234-b888-5ec0-bd98-d2896aed9ed7
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit has Deriv At coord Scale a3ff18fdf963: P2 M Ground Theory Heights  Heights Analytic Limit has Deriv At coord Scale a3ff18fdf963
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit has Deriv At coord Scale a3ff18fdf963 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit has Deriv At coord Scale a3ff18fdf963 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PHyperplaneDivisible.lean#L58-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PHyperplaneDivisible.lean#L58-L67

import Mathlib
import Definitions.hex_10.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StRegSectionParts
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_5f.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PHyperplaneDivisible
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
open Metric Set Filter Topology
open scoped Interval
noncomputable section
variable {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_hasDerivAt_coordScale_a3ff18fdf963 (i : Fin D) (z : Fin D → ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => coordScale i s z) (z i • Pi.single i (1 : ℂ)) t := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«hasDerivAt_coordScale» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_hasDerivAt_coordScale_a3ff18fdf963
