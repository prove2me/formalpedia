-- Prove2me | Theorems.hex_4d.hex_86.Thm_GlobalTheory_T_exists_rational_sub_bounded_infinite_small_finite
-- name    : GlobalTheory.T.exists_rational_sub_bounded_infinite_small_finite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T02:45:19.263623+00:00
-- url     : https://prove2.me/theorems/4d86a6f4-632b-5d14-9aa7-899e08a6a3db
-- title:
--   T: exists rational sub bounded infinite small finite
-- statement:
--   The T construction uses the exists rational sub bounded infinite small finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRationalSubBoundedInfiniteSmallFiniteStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRationalSubBoundedInfiniteSmallFiniteStatement.lean#L7-L8

import Mathlib
import Definitions.hex_8d.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalSubBoundedInfiniteSmallFinite
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_0f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalSubBoundedInfiniteSmallFiniteStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_rational_sub_bounded_infinite_small_finite : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (U : Set (Af E)), U ∈ nhds (0 : Af E) → ∃ R : ℝ, 0 ≤ R ∧ ∀ x : Ad E, ∃ ξ : E, ‖pInf E (x - algebraMap E (Ad E) ξ)‖ ≤ R ∧ pFin E (x - algebraMap E (Ad E) ξ) ∈ U := by sorry
