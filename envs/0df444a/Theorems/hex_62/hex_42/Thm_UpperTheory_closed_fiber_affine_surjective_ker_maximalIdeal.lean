-- Prove2me | Theorems.hex_62.hex_42.Thm_UpperTheory_closed_fiber_affine_surjective_ker_maximalIdeal
-- name    : UpperTheory.closed_fiber_affine_surjective_ker_maximalIdeal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:03:02.33884+00:00
-- url     : https://prove2.me/theorems/6242621e-73bb-5461-8a51-3f5be86d9767
-- title:
--   Upper Theory: closed fiber affine surjective ker maximal Ideal
-- statement:
--   The Upper Theory construction uses the closed fiber affine surjective ker maximal Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ClosedFiberAffineSurjectiveKerMaximalIdeal.lean#L8-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ClosedFiberAffineSurjectiveKerMaximalIdeal.lean#L8-L59

import Mathlib
import Definitions.hex_df.hex_71.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_GoodRoot
import Definitions.hex_24.hex_be.Def_Development_EtaleCohomology_EtaleSheaves_StandardChartsLineOne
import Definitions.hex_cb.hex_3a.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ClosedFiberAffineSurjectiveKerMaximalIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing GlobalTheory.EtC UpperTheory.Et LateralTheory.E.t_E2Cut LateralTheory.E.LineOneCut LateralTheory.E.StandardEtaleChartsMultivariableHensel

theorem UpperTheory.closed_fiber_affine_surjective_ker_maximalIdeal :
    ∀ (A : Type) [CommRing A] [IsLocalRing A] {X F : Scheme.{0}} [IsAffine X] (p : X ⟶ Spec (CommRingCat.of A)) (r : F ⟶ X) (c : F ⟶ Spec (CommRingCat.of (ResidueField A))),
      IsPullback r c p (cpt A) → IsAffine F ∧ Function.Surjective r.appTop.hom ∧ RingHom.ker r.appTop.hom = (maximalIdeal A).map (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (p).appTop).hom) := by sorry
