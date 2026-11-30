-- Prove2me | Theorems.hex_c8.hex_c3.Thm_Formalism_MainNotions_flipOneThree_Pf_nablaL_tr
-- name    : Formalism.MainNotions.flipOneThree.Pf.nablaL_tr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:02:01.892299+00:00
-- url     : https://prove2.me/theorems/c8c37a12-a645-5d84-a9ae-54d1ad31f0c0
-- title:
--   Pf: nabla L tr
-- statement:
--   The Pf construction uses the nabla L tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsRingChange.lean#L19-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsRingChange.lean#L19-L34

import Definitions.hex_84.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsLatticeMapSubIff
import Definitions.hex_af.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InvariantSectionsRingChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
variable {O₁ K₁ O₂ K₂ : Type} [CommRing O₁] [Field K₁] [Algebra O₁ K₁] [CommRing O₂] [Field K₂] [Algebra O₂ K₂]
  (J : Iso2 O₁ K₁ O₂ K₂)

theorem Formalism.MainNotions.flipOneThree.Pf.nablaL_tr (k n : ℕ) (ν : Fin n → ℕ) (g : Matrix (Fin k) (Fin k) K₁) (F : MvPolynomial (Fin k × Fin n) K₁)
    (hF : F ∈ nablaL O₁ K₁ k n ν g) : J.pm F ∈ nablaL O₂ K₂ k n ν (g.map J.φF) := by sorry
