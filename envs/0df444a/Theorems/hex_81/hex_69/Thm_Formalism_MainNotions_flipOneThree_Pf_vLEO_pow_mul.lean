-- Prove2me | Theorems.hex_81.hex_69.Thm_Formalism_MainNotions_flipOneThree_Pf_vLEO_pow_mul
-- name    : Formalism.MainNotions.flipOneThree.Pf.vLEO_pow_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:08:49.077792+00:00
-- url     : https://prove2.me/theorems/81693698-cb77-4827-aae8-dad8c526e1e7
-- title:
--   Pf: v LEO pow mul
-- statement:
--   The Pf construction uses the v LEO pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoSumBoundOfMapsSplitting.lean#L57-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoSumBoundOfMapsSplitting.lean#L57-L86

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

theorem Formalism.MainNotions.flipOneThree.Pf.vLEO_pow_mul {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ}
    (hp0 : (p : O) ≠ 0) (hpm : ¬ IsUnit (p : O)) {z : O} (hz : z ≠ 0) {D : ℝ} (k : ℕ) (h : vLEO p z D) :
    vLEO p ((p : O) ^ k * z) (D + k) := by sorry
