-- Prove2me | Theorems.hex_b2.hex_75.Thm_GroundTheory_Automorphic_CuspidalSpectrum_IsContRep_of_eq
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.IsContRep.of_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:13:19.815085+00:00
-- url     : https://prove2.me/theorems/b275b4ce-27bb-531b-88b5-e90c3c7428e2
-- title:
--   Is Cont Rep: of eq
-- statement:
--   The Is Cont Rep construction uses the of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsContinuous.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsContinuous.lean#L43-L44

import Mathlib
import Definitions.hex_bb.hex_6e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsIsOpenForallCuspRepTFinOneEq
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
import Definitions.hex_f1.hex_76.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsArchConv
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_4b.hex_d5.Def_GroundTheory_AutomorphicForms_GKModules_VectorKernel
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_13.hex_a6.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm RightCosetSpace Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
variable {μ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.IsContRep.of_eq {φ ψ : Lp ℂ 2 (quotientMeasure Γ₁ μ)} {F : normOneGL K n → ℂ}
    (h : IsContRep μ φ F) (e : φ = ψ) : IsContRep μ ψ F := by sorry
