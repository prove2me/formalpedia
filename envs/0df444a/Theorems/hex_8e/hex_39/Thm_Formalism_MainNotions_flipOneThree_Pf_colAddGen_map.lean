-- Prove2me | Theorems.hex_8e.hex_39.Thm_Formalism_MainNotions_flipOneThree_Pf_colAddGen_map
-- name    : Formalism.MainNotions.flipOneThree.Pf.colAddGen_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:58:28.370419+00:00
-- url     : https://prove2.me/theorems/8e394b68-5da4-586d-9af2-d6a96069a7c6
-- title:
--   Pf: col Add Gen map
-- statement:
--   The Pf construction uses the col Add Gen map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/IsLatticeMapSubIff.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/IsLatticeMapSubIff.lean#L14-L23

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
variable {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)

theorem Formalism.MainNotions.flipOneThree.Pf.colAddGen_map {r n : ℕ} (l j : Fin n) (f : MvPolynomial (Fin r × Fin n) A) :
    colAddGen B l j (map φ f) = map φ (colAddGen A l j f) := by sorry
