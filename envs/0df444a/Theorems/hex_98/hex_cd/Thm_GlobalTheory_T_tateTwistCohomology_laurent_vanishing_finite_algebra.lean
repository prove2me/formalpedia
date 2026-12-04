-- Prove2me | Theorems.hex_98.hex_cd.Thm_GlobalTheory_T_tateTwistCohomology_laurent_vanishing_finite_algebra
-- name    : GlobalTheory.T.tateTwistCohomology_laurent_vanishing_finite_algebra
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:14:07.069217+00:00
-- url     : https://prove2.me/theorems/98cd3b60-27c4-54a9-a101-32670be44c87
-- title:
--   T: tate Twist Cohomology laurent vanishing finite algebra
-- statement:
--   The T construction uses the tate Twist Cohomology laurent vanishing finite algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistCohomologyLaurentVanishingFiniteAlgebraStatement.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistCohomologyLaurentVanishingFiniteAlgebraStatement.lean#L8-L12

import Mathlib
import Definitions.hex_55.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyLaurentVanishingFiniteAlgebra
import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_6c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyLaurentVanishingFiniteAlgebraStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial GlobalTheory.EtC GlobalTheory.EtC.GmStep
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tateTwistCohomology_laurent_vanishing_finite_algebra : ∀ (q : ℕ) [NeZero q] (n : ℤ), (∀ (A : Type) [CommRing A] [IsNoetherianRing A], SH A → IsUnit (q : A) →
    ∀ m i : ℤ, 2 ≤ m → m < n → Subsingleton (Ht q (sp (LaurentPolynomial A)) m i)) →
  ∀ (A : Type) [CommRing A] [IsNoetherianRing A], SH A → IsUnit (q : A) → ∀ (T : Type) [CommRing T] [Algebra A T],
  Module.Finite A T → ∀ s i : ℤ, 2 ≤ s → s < n → Subsingleton (Ht q (sp (LaurentPolynomial T)) s i) := by sorry
