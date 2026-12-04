-- Prove2me | Theorems.hex_ac.hex_23.Thm_GroundTheory_Automorphic_CuspidalSpectrum_retractOne_mul_infEmb
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.retractOne_mul_infEmb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:22:28.319828+00:00
-- url     : https://prove2.me/theorems/ac234dd9-f2b5-5a0f-994f-76d0e92a6f6e
-- title:
--   Cuspidal Spectrum: retract One mul inf Emb
-- statement:
--   The Cuspidal Spectrum construction uses the retract One mul inf Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsAreCuspForms.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsAreCuspForms.lean#L44-L46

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.retractOne_mul_infEmb (g : AdelicGLn.AdelicGL K n) (a : archGroup K n) :
    retractOne (g * infEmb K n a) = retractOne g * archP K n a := by sorry
