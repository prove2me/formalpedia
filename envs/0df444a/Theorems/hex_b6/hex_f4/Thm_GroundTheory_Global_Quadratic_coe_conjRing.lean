-- Prove2me | Theorems.hex_b6.hex_f4.Thm_GroundTheory_Global_Quadratic_coe_conjRing
-- name    : GroundTheory.Global.Quadratic.coe_conjRing
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:32.008205+00:00
-- url     : https://prove2.me/theorems/b6f42623-6dd2-5d40-a58a-ea1c7e1fa0ec
-- title:
--   Quadratic: coe conj Ring
-- statement:
--   The Quadratic construction uses the coe conj Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticLegendre.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticLegendre.lean#L51-L52

import Mathlib
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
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
noncomputable section
open NumberField IsDedekindDomain Module
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

theorem GroundTheory.Global.Quadratic.coe_conjRing (x : 𝓞 K) : ((conjRing K x : 𝓞 K) : K) = conj K (x : K) := by sorry
