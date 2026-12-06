-- Prove2me | Theorems.hex_59.hex_76.Thm_GroundTheory_Global_DirichletHecke_mem_adicCompletionIntegers_iff_norm_le
-- name    : GroundTheory.Global.DirichletHecke.mem_adicCompletionIntegers_iff_norm_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:47:45.577777+00:00
-- url     : https://prove2.me/theorems/5976b138-8573-5b46-a82a-c29548288dba
-- title:
--   Dirichlet Hecke: mem adic Completion Integers iff norm le
-- statement:
--   The Dirichlet Hecke construction uses the mem adic Completion Integers iff norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticDirichletConductor.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticDirichletConductor.lean#L26-L30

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

theorem GroundTheory.Global.DirichletHecke.mem_adicCompletionIntegers_iff_norm_le (x : v.adicCompletion ℚ) :
    x ∈ v.adicCompletionIntegers ℚ ↔ ‖padicRingEquiv v x‖ ≤ 1 := by sorry
