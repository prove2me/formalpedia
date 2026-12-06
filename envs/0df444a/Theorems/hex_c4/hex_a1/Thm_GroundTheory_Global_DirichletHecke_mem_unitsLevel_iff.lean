-- Prove2me | Theorems.hex_c4.hex_a1.Thm_GroundTheory_Global_DirichletHecke_mem_unitsLevel_iff
-- name    : GroundTheory.Global.DirichletHecke.mem_unitsLevel_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:58:13.764692+00:00
-- url     : https://prove2.me/theorems/c4a1caea-a0e6-5d2b-968f-938d53afe10e
-- title:
--   Dirichlet Hecke: mem units Level iff
-- statement:
--   The Dirichlet Hecke construction uses the mem units Level iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticDirichletConductor.lean#L60-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticDirichletConductor.lean#L60-L73

import Mathlib
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke
import Definitions.hex_ef.hex_47.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticDirichletConductor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology WithZero
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {v : HeightOneSpectrum (𝓞 ℚ)}

theorem GroundTheory.Global.DirichletHecke.mem_unitsLevel_iff (a : (v.adicCompletion ℚ)ˣ) (n : ℕ) :
    a ∈ unitsLevel v n ↔ ‖padicRingEquiv v (a : v.adicCompletion ℚ)‖ = 1 ∧
      ‖padicRingEquiv v (a : v.adicCompletion ℚ) - 1‖ ≤ ((prime v : ℝ) ^ n)⁻¹ := by sorry
