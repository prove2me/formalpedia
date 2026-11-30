-- Prove2me | Theorems.hex_bb.hex_75.Thm_UpperTheory_V_UnitaryThreeInertia_Rel_decompose_mem_of_mem_Kj
-- name    : UpperTheory.V.UnitaryThreeInertia.Rel.decompose_mem_of_mem_Kj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:20:52.611823+00:00
-- url     : https://prove2.me/theorems/bb750740-8329-419d-885b-e9e56c6c7e59
-- title:
--   Rel: decompose mem of mem Kj
-- statement:
--   The Rel construction uses the decompose mem of mem Kj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RelAlg.lean#L229-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RelAlg.lean#L229-L251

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

theorem UpperTheory.V.UnitaryThreeInertia.Rel.decompose_mem_of_mem_Kj [Finite A] {J : Ideal A} (hJ : J.IsHomogeneous 𝒜) (j : ℤ) {y : A}
    (hy : y ∈ Kj 𝒜 J j) : (DirectSum.decompose 𝒜 y j : A) ∈ maximalIdeal A * J := by sorry
