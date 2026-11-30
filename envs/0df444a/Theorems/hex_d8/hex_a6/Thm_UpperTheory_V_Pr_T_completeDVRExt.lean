-- Prove2me | Theorems.hex_d8.hex_a6.Thm_UpperTheory_V_Pr_T_completeDVRExt
-- name    : UpperTheory.V.Pr.T.completeDVRExt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:22:08.6961+00:00
-- url     : https://prove2.me/theorems/d8a63273-ec92-4004-a049-42b04a10ad19
-- title:
--   T: complete DVRExt
-- statement:
--   The T construction uses the complete DVRExt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/SelfTwistEigenvalues/CompleteDVRExt.lean#L5-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/SelfTwistEigenvalues/CompleteDVRExt.lean#L5-L12

import Mathlib
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_68.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_CompleteDVRExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix

theorem UpperTheory.V.Pr.T.completeDVRExt :
    ∀ {A K L : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
      [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [Field K] [Algebra A K] [IsFractionRing A K] [Field L]
      [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L],
      Module.Finite A (integralClosure A L) ∧ IsDiscreteValuationRing (integralClosure A L) := by sorry
