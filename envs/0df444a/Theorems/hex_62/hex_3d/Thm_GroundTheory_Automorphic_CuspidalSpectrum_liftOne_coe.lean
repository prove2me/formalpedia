-- Prove2me | Theorems.hex_62.hex_3d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_liftOne_coe
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.liftOne_coe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:22:11.57343+00:00
-- url     : https://prove2.me/theorems/623d3b66-195d-59c1-8851-3a06a7ccde0d
-- title:
--   Cuspidal Spectrum: lift One coe
-- statement:
--   The Cuspidal Spectrum construction uses the lift One coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsAreCuspForms.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsAreCuspForms.lean#L57-L59

import Mathlib
import Definitions.hex_13.hex_a6.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsContinuous
import Definitions.hex_e0.hex_c0.Def_GroundTheory_AutomorphicForms_GKModules_KernelCalculus
import Definitions.hex_64.hex_93.Def_GroundTheory_AutomorphicForms_DiscreteSpectrumAbstract
import Definitions.hex_70.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsAreCuspForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm RightCosetSpace Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n

theorem GroundTheory.Automorphic.CuspidalSpectrum.liftOne_coe (F : normOneGL K n → ℂ) (x : normOneGL K n) :
    liftOne F (x : AdelicGLn.AdelicGL K n) = F x := by sorry
