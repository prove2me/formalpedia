-- Prove2me | Theorems.hex_cd.hex_26.Thm_GroundTheory_Global_Quadratic_conj_smul_sub_mem_span
-- name    : GroundTheory.Global.Quadratic.conj_smul_sub_mem_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:09:16.971701+00:00
-- url     : https://prove2.me/theorems/cd26a855-9d17-5375-9092-e00d74567aa1
-- title:
--   Quadratic: conj smul sub mem span
-- statement:
--   The Quadratic construction uses the conj smul sub mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticLegendre.lean#L84-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticLegendre.lean#L84-L100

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

theorem GroundTheory.Global.Quadratic.conj_smul_sub_mem_span (x : 𝓞 K) :
    conj K • x - x ∈ Ideal.span {sqrtDiscr K} := by sorry
