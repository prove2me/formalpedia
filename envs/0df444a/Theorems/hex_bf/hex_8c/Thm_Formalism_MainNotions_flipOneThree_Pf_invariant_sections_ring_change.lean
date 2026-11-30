-- Prove2me | Theorems.hex_bf.hex_8c.Thm_Formalism_MainNotions_flipOneThree_Pf_invariant_sections_ring_change
-- name    : Formalism.MainNotions.flipOneThree.Pf.invariant_sections_ring_change
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:11:16.569606+00:00
-- url     : https://prove2.me/theorems/bf8cb095-0614-4cf7-b7c5-49ed23a63f45
-- title:
--   Pf: invariant sections ring change
-- statement:
--   The Pf construction uses the invariant sections ring change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsRingChange.lean#L46-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsRingChange.lean#L46-L64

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

theorem Formalism.MainNotions.flipOneThree.Pf.invariant_sections_ring_change (m : ℕ) (lam : Fin (m + 1) → ℤ) (Λ : Submodule O₁ (Fin (m + 1) → K₁))
    (F : MvPolynomial (Fin (m + 1) × Fin (m + 1)) K₁) (hF : F ∈ H0 O₁ m lam Λ) :
    J.pm F ∈ H0 O₂ m lam (mapSub J Λ) := by sorry
