-- Prove2me | Theorems.hex_c6.hex_33.Thm_Formalism_MainNotions_flipOneThree_Pf_isLattice_mapSub_iff
-- name    : Formalism.MainNotions.flipOneThree.Pf.isLattice_mapSub_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:00:22.876753+00:00
-- url     : https://prove2.me/theorems/c6330f8a-d24a-5358-ae7e-5a2e3e490972
-- title:
--   Pf: is Lattice map Sub iff
-- statement:
--   The Pf construction uses the is Lattice map Sub iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/IsLatticeMapSubIff.lean#L165-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/IsLatticeMapSubIff.lean#L165-L166

import Definitions.hex_4b.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RingIndep
import Definitions.hex_fd.hex_32.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MemColSpanIff
import Definitions.hex_84.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsLatticeMapSubIff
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
variable {R₁ F₁ R₂ F₂ : Type} [CommRing R₁] [Field F₁] [Algebra R₁ F₁] [CommRing R₂] [Field F₂] [Algebra R₂ F₂]
variable (J : Iso2 R₁ F₁ R₂ F₂) {k : ℕ}

theorem Formalism.MainNotions.flipOneThree.Pf.isLattice_mapSub_iff (L : Submodule R₁ (Fin k → F₁)) : IsLattice R₁ L ↔ IsLattice R₂ (mapSub J L) := by sorry
