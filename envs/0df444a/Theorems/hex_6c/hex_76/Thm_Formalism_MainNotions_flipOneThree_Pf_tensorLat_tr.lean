-- Prove2me | Theorems.hex_6c.hex_76.Thm_Formalism_MainNotions_flipOneThree_Pf_tensorLat_tr
-- name    : Formalism.MainNotions.flipOneThree.Pf.tensorLat_tr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:04:08.969585+00:00
-- url     : https://prove2.me/theorems/6c7696d1-42bc-5bb5-ab2f-bf3f258323ad
-- title:
--   Pf: tensor Lat tr
-- statement:
--   The Pf construction uses the tensor Lat tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsRingChange.lean#L66-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsRingChange.lean#L66-L83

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

theorem Formalism.MainNotions.flipOneThree.Pf.tensorLat_tr {S : Type*} [Fintype S] {k n : ℕ} (M : S → Submodule O₁ (MvPolynomial (Fin k × Fin n) K₁))
    (M' : S → Submodule O₂ (MvPolynomial (Fin k × Fin n) K₂)) (h : ∀ s F, F ∈ M s → J.pm F ∈ M' s) :
    ∀ P ∈ tensorLat O₁ K₁ M, J.pm P ∈ tensorLat O₂ K₂ M' := by sorry
