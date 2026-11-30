-- Prove2me | Theorems.hex_b1.hex_68.Thm_UpperTheory_V_UnitaryThreeInertia_Rel_exists_gens_wt
-- name    : UpperTheory.V.UnitaryThreeInertia.Rel.exists_gens_wt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:21:06.29796+00:00
-- url     : https://prove2.me/theorems/b168750b-3287-48e4-9203-ec7b3d68f48c
-- title:
--   Rel: exists gens wt
-- statement:
--   The Rel construction uses the exists gens wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RelAlg.lean#L266-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RelAlg.lean#L266-L298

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

theorem UpperTheory.V.UnitaryThreeInertia.Rel.exists_gens_wt [Finite A] [Finite (ResidueField O)] {J : Ideal A} (hJ : J.IsHomogeneous 𝒜) (j : ℤ) (n : ℕ)
    (hc : Nat.card (J.map (Ideal.Quotient.mk (Kj 𝒜 J j))) ≤ Nat.card (ResidueField O) ^ n) :
    ∃ f : Fin n → A, (∀ i, f i ∈ J ∧ f i ∈ 𝒜 j) ∧
      ∀ x ∈ J, (DirectSum.decompose 𝒜 x j : A) ∈ Ideal.span (Set.range f) ⊔ maximalIdeal A * J := by sorry
