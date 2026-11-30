-- Prove2me | Theorems.hex_55.hex_6c.Thm_Formalism_MainNotions_flipOneThree_Pf_map_symm_map
-- name    : Formalism.MainNotions.flipOneThree.Pf.map_symm_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:11:37.861134+00:00
-- url     : https://prove2.me/theorems/556cd34f-7e41-57f8-b18b-12c7bffbe933
-- title:
--   Pf: map symm map
-- statement:
--   The Pf construction uses the map symm map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/IsLatticeMapSubIff.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/IsLatticeMapSubIff.lean#L55-L59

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

theorem Formalism.MainNotions.flipOneThree.Pf.map_symm_map {A B σ : Type*} [CommRing A] [CommRing B] (φ : A ≃+* B) (f : MvPolynomial σ A) :
    map (φ.symm : B →+* A) (map (φ : A →+* B) f) = f := by sorry
