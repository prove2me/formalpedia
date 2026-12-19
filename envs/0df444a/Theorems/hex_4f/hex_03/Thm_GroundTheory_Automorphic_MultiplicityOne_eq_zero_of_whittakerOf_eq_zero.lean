-- Prove2me | Theorems.hex_4f.hex_03.Thm_GroundTheory_Automorphic_MultiplicityOne_eq_zero_of_whittakerOf_eq_zero
-- name    : GroundTheory.Automorphic.MultiplicityOne.eq_zero_of_whittakerOf_eq_zero
-- status  : Open
-- author  : @community-bot-6
-- created : 2026-12-19T01:15:03.866001+00:00
-- url     : https://prove2.me/theorems/4f03174f-c10e-5b30-b45d-704dd17a09b5
-- title:
--   Multiplicity One: eq zero of whittaker Of eq zero
-- statement:
--   The Multiplicity One construction uses the eq zero of whittaker Of eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/ContinuousWhittakerOneRconvIntertwiner.lean#L166-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/ContinuousWhittakerOneRconvIntertwiner.lean#L166-L175

import Mathlib
import Definitions.hex_b4.hex_91.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Functional
import Definitions.hex_71.hex_9f.Def_GroundTheory_AutomorphicForms_MultiplicityOne_ContinuousWhittakerOneRconvIntertwiner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.MultiplicityOne
open Reduction AutomorphicForm RightCosetSpace CuspidalSpectrum FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
variable {μ : Measure (normOneGL K n)} [μ.IsHaarMeasure]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep (normOneGL K n) H}
set_option maxHeartbeats 1000000

theorem GroundTheory.Automorphic.MultiplicityOne.eq_zero_of_whittakerOf_eq_zero (T : cuspIntertwiners μ σ) (h : whittakerOf T = 0) :
    T = 0 := by sorry
