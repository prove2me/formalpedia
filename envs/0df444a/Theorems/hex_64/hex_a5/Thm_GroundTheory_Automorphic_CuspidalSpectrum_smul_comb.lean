-- Prove2me | Theorems.hex_64.hex_a5.Thm_GroundTheory_Automorphic_CuspidalSpectrum_smul_comb
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.smul_comb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:14:51.538491+00:00
-- url     : https://prove2.me/theorems/64a59003-da27-5de0-a344-4cd416ddcfa6
-- title:
--   Cuspidal Spectrum: smul comb
-- statement:
--   The Cuspidal Spectrum construction uses the smul comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsContinuous.lean#L53-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsContinuous.lean#L53-L57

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
omit [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.CuspidalSpectrum.smul_comb {E : Type*} [AddCommGroup E] [Module ℂ E] (X : E) (r i c : ℂ) :
    r • (c • X) + Complex.I • (i • (c • X)) = c • ((r + i * Complex.I) • X) := by sorry
