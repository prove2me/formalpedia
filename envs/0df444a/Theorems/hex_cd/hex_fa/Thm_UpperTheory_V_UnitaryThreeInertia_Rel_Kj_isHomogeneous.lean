-- Prove2me | Theorems.hex_cd.hex_fa.Thm_UpperTheory_V_UnitaryThreeInertia_Rel_Kj_isHomogeneous
-- name    : UpperTheory.V.UnitaryThreeInertia.Rel.Kj_isHomogeneous
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:32:49.237653+00:00
-- url     : https://prove2.me/theorems/cdfa5df6-0a13-5c3c-a735-3db0e36d6579
-- title:
--   Rel: Kj is Homogeneous
-- statement:
--   The Rel construction uses the Kj is Homogeneous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RelAlg.lean#L226-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RelAlg.lean#L226-L227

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

theorem UpperTheory.V.UnitaryThreeInertia.Rel.Kj_isHomogeneous [Finite A] {J : Ideal A} (hJ : J.IsHomogeneous 𝒜) (j : ℤ) : (Kj 𝒜 J j).IsHomogeneous 𝒜 := by sorry
