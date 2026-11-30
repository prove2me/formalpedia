-- Prove2me | Theorems.hex_73.hex_be.Thm_Formalism_MainNotions_flipOneThree_Pf_vO_eq
-- name    : Formalism.MainNotions.flipOneThree.Pf.vO_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:03:48.112198+00:00
-- url     : https://prove2.me/theorems/73beeeb5-9df4-54a4-9710-788042414f94
-- title:
--   Pf: v O eq
-- statement:
--   The Pf construction uses the v O eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoSumBoundOfMapsSplitting.lean#L33-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoSumBoundOfMapsSplitting.lean#L33-L55

import Definitions.hex_ad.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoUpperBoundSmallDepth
import Definitions.hex_c8.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoSumBoundOfMapsSplitting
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.vO_eq {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ} {z : O} (hz : z ≠ 0) :
    vO p z = (((((IsDiscreteValuationRing.addVal O z).toNat : ℤ) : ℚ) / (ramE p O : ℚ) : ℚ) : WithTop ℚ) := by sorry
