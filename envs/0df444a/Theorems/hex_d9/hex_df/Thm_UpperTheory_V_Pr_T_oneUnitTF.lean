-- Prove2me | Theorems.hex_d9.hex_df.Thm_UpperTheory_V_Pr_T_oneUnitTF
-- name    : UpperTheory.V.Pr.T.oneUnitTF
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:29:00.740839+00:00
-- url     : https://prove2.me/theorems/d9dff331-09dd-4f67-8d55-e03c18a3c324
-- title:
--   T: one Unit TF
-- statement:
--   The T construction uses the one Unit TF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/SelfTwistEigenvalues/OneUnitTF.lean#L5-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/SelfTwistEigenvalues/OneUnitTF.lean#L5-L40

import Mathlib
import Definitions.hex_7d.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_OneUnitTF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix

theorem UpperTheory.V.Pr.T.oneUnitTF :
    ∀ {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (x : R) (n : ℕ),
      n ≠ 0 → x - 1 ∈ IsLocalRing.maximalIdeal R → x ^ n = 1 → x = 1 := by sorry
