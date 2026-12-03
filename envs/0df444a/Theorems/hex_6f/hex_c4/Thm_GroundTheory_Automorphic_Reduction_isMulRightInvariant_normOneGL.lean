-- Prove2me | Theorems.hex_6f.hex_c4.Thm_GroundTheory_Automorphic_Reduction_isMulRightInvariant_normOneGL
-- name    : GroundTheory.Automorphic.Reduction.isMulRightInvariant_normOneGL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:28:19.844393+00:00
-- url     : https://prove2.me/theorems/6fc4ee35-4cac-5386-b3e2-e96a83c77e21
-- title:
--   Reduction: is Mul Right Invariant norm One GL
-- statement:
--   The Reduction construction uses the is Mul Right Invariant norm One GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/Unimodular.lean#L69-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/Unimodular.lean#L69-L72

import Mathlib
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_3b.hex_e4.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Unimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.Reduction.isMulRightInvariant_normOneGL (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant := by sorry
