-- Prove2me | Theorems.hex_ab.hex_2e.Thm_GroundTheory_Automorphic_sq_two_omega_sub
-- name    : GroundTheory.Automorphic.sq_two_omega_sub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T12:51:58.961159+00:00
-- url     : https://prove2.me/theorems/ab2e9167-236d-5403-8bf3-21b5799466c2
-- title:
--   Automorphic: sq two omega sub
-- statement:
--   The Automorphic construction uses the sq two omega sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianBinaryValues.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianBinaryValues.lean#L17-L21

import Mathlib
import Definitions.hex_25.hex_45.Def_GroundTheory_AutomorphicForms_HermitianLocalSplit
import Definitions.hex_45.hex_16.Def_GroundTheory_GlobalFields_Adele_WeakApprox
import Definitions.hex_16.hex_90.Def_GroundTheory_GlobalFields_Adele_BaseChange_FiniteMap
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_ce.hex_b4.Def_GroundTheory_AutomorphicForms_HermitianBinaryValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open NumberField IsDedekindDomain GroundTheory.Global Filter
variable {K : Type*} [Field K]

theorem GroundTheory.Automorphic.sq_two_omega_sub {γ t : K} :
    ((2 : QuadraticAlgebra K (-γ) t) * QuadraticAlgebra.omega - algebraMap K _ t) ^ 2 =
      algebraMap K _ (t ^ 2 - 4 * γ) := by sorry
