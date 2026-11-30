-- Prove2me | Theorems.hex_b7.hex_6e.Thm_Formalism_MainNotions_flipOneThree_Pf_Ar_add
-- name    : Formalism.MainNotions.flipOneThree.Pf.Ar_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:55:08.427304+00:00
-- url     : https://prove2.me/theorems/b76e774c-21de-5bc6-855e-2957836c51e3
-- title:
--   Pf: Ar add
-- statement:
--   The Pf construction uses the Ar add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FactorsLEOfIndex.lean#L130-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FactorsLEOfIndex.lean#L130-L138

import Definitions.hex_ad.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoUpperBoundSmallDepth
import Definitions.hex_fc.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorsLEOfIndex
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

theorem Formalism.MainNotions.flipOneThree.Pf.Ar_add {n' m : ℕ} (TT : Finset (Fin n')) (lam0 : Fin n' → Fin (m + 1) → ℤ) :
    Ar 1 lam0 = Ar 1 (topW TT lam0) + Ar 1 (othW TT lam0) := by sorry
