-- Prove2me | Theorems.hex_73.hex_60.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restricted_bounds_weaken_from_seven_to_six
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.restricted_bounds_weaken_from_seven_to_six
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:34:54.92955+00:00
-- url     : https://prove2.me/theorems/73609c23-d6cc-5955-aece-93f9f629f57f
-- title:
--   Symmetric Form Blocks: restricted bounds weaken from seven to six
-- statement:
--   The Symmetric Form Blocks construction uses the restricted bounds weaken from seven to six property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestrictedBoundsWeakenFromSevenToSix.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestrictedBoundsWeakenFromSevenToSix.lean#L18-L22

import Definitions.hex_70.hex_72.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PositiveOfDimensionChange
import Definitions.hex_d6.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BejjSmulLeft
import Definitions.hex_a9.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestrictedBoundsWeakenFromSevenToSix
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

theorem Formalism.MainNotions.G.SymmetricFormBlocks.restricted_bounds_weaken_from_seven_to_six (D : Formalism.BasicNotions.D7) (h : RestOpen7E D) : RestOpen6E D := by sorry
