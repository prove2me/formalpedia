-- Prove2me | Theorems.hex_b3.hex_b2.Thm_GroundTheory_Automorphic_CuspidalSpectrum_topologicalClosure_map_centralCuspForms
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.topologicalClosure_map_centralCuspForms
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T01:57:51.260212+00:00
-- url     : https://prove2.me/theorems/b3b27394-b86a-5870-98fa-cedad9627d48
-- title:
--   Cuspidal Spectrum: topological Closure map central Cusp Forms
-- statement:
--   The Cuspidal Spectrum construction uses the topological Closure map central Cusp Forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents.lean#L70-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents.lean#L70-L85

import Mathlib
import Definitions.hex_bb.hex_bc.Def_GroundTheory_AutomorphicForms_L2LocalComponents_LocalComponents
import Definitions.hex_4a.hex_b2.Def_GroundTheory_AutomorphicForms_L2LocalComponents_NonEmpty
import Definitions.hex_27.hex_ad.Def_GroundTheory_AutomorphicForms_L2LocalComponents
import Theorems.hex_56.hex_09.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_topologicalClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.CuspidalSpectrum.topologicalClosure_map_centralCuspForms :
    ((centralCuspForms K n).map (cuspVecL μ)).topologicalClosure = ⊤ := by sorry
