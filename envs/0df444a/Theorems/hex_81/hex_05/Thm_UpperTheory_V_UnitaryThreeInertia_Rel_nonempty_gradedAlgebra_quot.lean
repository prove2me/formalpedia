-- Prove2me | Theorems.hex_81.hex_05.Thm_UpperTheory_V_UnitaryThreeInertia_Rel_nonempty_gradedAlgebra_quot
-- name    : UpperTheory.V.UnitaryThreeInertia.Rel.nonempty_gradedAlgebra_quot
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:30:21.603701+00:00
-- url     : https://prove2.me/theorems/81057374-30db-4640-a3c1-dd47812d30b3
-- title:
--   Rel: nonempty graded Algebra quot
-- statement:
--   The Rel construction uses the nonempty graded Algebra quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RelAlg.lean#L311-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RelAlg.lean#L311-L321

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_57.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_RelAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.Rel
variable {O A : Type} [CommRing O] [IsLocalRing O] [CommRing A] [Algebra O A] [IsCO O A]
  (𝒜 : ℤ → Submodule O A) [GradedAlgebra 𝒜]

theorem UpperTheory.V.UnitaryThreeInertia.Rel.nonempty_gradedAlgebra_quot {B : Type} [CommRing B] [Algebra O B] (φ : A →ₐ[O] B)
    (hφ : Function.Surjective φ) (hk : (RingHom.ker φ).IsHomogeneous 𝒜) :
    Nonempty (GradedAlgebra fun j => (𝒜 j).map φ.toLinearMap) := by sorry
