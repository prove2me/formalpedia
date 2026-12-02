-- Prove2me | Theorems.hex_75.hex_0e.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restricted_bounds_weaken_from_nine_to_eight
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.restricted_bounds_weaken_from_nine_to_eight
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T12:39:39.530588+00:00
-- url     : https://prove2.me/theorems/750ec6d6-3b62-5a12-bf15-486cd5cbc1f6
-- title:
--   Symmetric Form Blocks: restricted bounds weaken from nine to eight
-- statement:
--   The Symmetric Form Blocks construction uses the restricted bounds weaken from nine to eight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestrictedBoundsWeakenFromNineToEight.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestrictedBoundsWeakenFromNineToEight.lean#L18-L21

import Definitions.hex_a6.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestrictedBoundsWeakenFromEightToSeven
import Definitions.hex_f4.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDirOfLvl
import Definitions.hex_06.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestrictedBoundsWeakenFromNineToEight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction

theorem Formalism.MainNotions.G.SymmetricFormBlocks.restricted_bounds_weaken_from_nine_to_eight (D : Formalism.BasicNotions.D7) (h : RestOpen9E D) : RestOpen8E D := by sorry
