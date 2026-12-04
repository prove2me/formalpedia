-- Prove2me | Theorems.hex_75.hex_80.Thm_GroundTheory_Automorphic_CuspidalSpectrum_continuous_quotFun
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.continuous_quotFun
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:24:54.905485+00:00
-- url     : https://prove2.me/theorems/7580e86c-02a4-52c0-afbe-16bd6598fafc
-- title:
--   Cuspidal Spectrum: continuous quot Fun
-- statement:
--   The Cuspidal Spectrum construction uses the continuous quot Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsContRep.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsContRep.lean#L29-L31

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_90.hex_02.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_IsHilbertSchmidtOfAeEqDual
import Definitions.hex_61.hex_5d.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsContRep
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
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm RightCosetSpace Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n

theorem GroundTheory.Automorphic.CuspidalSpectrum.continuous_quotFun {F : normOneGL K n → ℂ} (hF : ∀ γ ∈ Γ₁, ∀ y, F (γ * y) = F y)
    (hc : Continuous F) : Continuous (quotFun F hF) := by sorry
