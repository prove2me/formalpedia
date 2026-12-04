-- Prove2me | Theorems.hex_c3.hex_2f.Thm_GroundTheory_Automorphic_Whittaker_isMulRightInvariant_finite
-- name    : GroundTheory.Automorphic.Whittaker.isMulRightInvariant_finite
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:21:52.801675+00:00
-- url     : https://prove2.me/theorems/c32f6846-c956-54c3-ac54-3a40cb6446d1
-- title:
--   Whittaker: is Mul Right Invariant finite
-- statement:
--   The Whittaker construction uses the is Mul Right Invariant finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/FiniteAdelicHaar.lean#L15-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/FiniteAdelicHaar.lean#L15-L67

import Mathlib
import Definitions.hex_6f.hex_23.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalHaar
import Definitions.hex_17.hex_16.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteAdelicDistribution
import Definitions.hex_0b.hex_30.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteAdelicHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Measure Topology Filter Set IsDedekindDomain NumberField
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Whittaker
noncomputable section
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)

theorem GroundTheory.Automorphic.Whittaker.isMulRightInvariant_finite (μ : Measure (AdelicGLn.FiniteAdelicGL K n)) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant := by sorry
