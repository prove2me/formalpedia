-- Prove2me | Theorems.hex_b1.hex_ed.Thm_UpperTheory_exists_fiber_pullback_square_of_open_immersions
-- name    : UpperTheory.exists_fiber_pullback_square_of_open_immersions
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:03:00.008229+00:00
-- url     : https://prove2.me/theorems/b1ed3a2b-bbd7-5d1a-84b5-43491b05f341
-- title:
--   Upper Theory: exists fiber pullback square of open immersions
-- statement:
--   The Upper Theory construction uses the exists fiber pullback square of open immersions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsFiberPullbackSquareOfOpenImmersions.lean#L8-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsFiberPullbackSquareOfOpenImmersions.lean#L8-L78

import Mathlib
import Definitions.hex_df.hex_71.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_GoodRoot
import Definitions.hex_24.hex_be.Def_Development_EtaleCohomology_EtaleSheaves_StandardChartsLineOne
import Definitions.hex_fa.hex_48.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsFiberPullbackSquareOfOpenImmersions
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

theorem UpperTheory.exists_fiber_pullback_square_of_open_immersions :
    ∀ (A : Type) [CommRing A] [IsLocalRing A] {Z U V : Scheme.{0}} (p : Z ⟶ Spec (CommRingCat.of A)) (ι₁ : U ⟶ Z) (ι₂ : V ⟶ Z),
      ∃ (r : pullback (fibMap p ι₁) (fibMap p ι₂) ⟶ pullback ι₁ ι₂) (c : pullback (fibMap p ι₁) (fibMap p ι₂) ⟶ Spec (CommRingCat.of (ResidueField A))),
        IsPullback r c (pullback.fst ι₁ ι₂ ≫ ι₁ ≫ p) (cpt A) ∧
        r ≫ pullback.fst ι₁ ι₂ = pullback.fst (fibMap p ι₁) (fibMap p ι₂) ≫ pullback.fst (ι₁ ≫ p) (cpt A) ∧
        r ≫ pullback.snd ι₁ ι₂ = pullback.snd (fibMap p ι₁) (fibMap p ι₂) ≫ pullback.fst (ι₂ ≫ p) (cpt A) := by sorry
