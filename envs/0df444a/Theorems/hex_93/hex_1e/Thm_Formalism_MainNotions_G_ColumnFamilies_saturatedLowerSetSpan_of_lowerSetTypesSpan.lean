-- Prove2me | Theorems.hex_93.hex_1e.Thm_Formalism_MainNotions_G_ColumnFamilies_saturatedLowerSetSpan_of_lowerSetTypesSpan
-- name    : Formalism.MainNotions.G.ColumnFamilies.saturatedLowerSetSpan_of_lowerSetTypesSpan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:03:09.173972+00:00
-- url     : https://prove2.me/theorems/931e0e55-9be1-55eb-a563-b3e6299e1807
-- title:
--   Column Families: saturated Lower Set Span of lower Set Types Span
-- statement:
--   The Column Families construction uses the saturated Lower Set Span of lower Set Types Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SaturatedLowerSetSpanOfLowerSetTypesSpan.lean#L90-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SaturatedLowerSetSpanOfLowerSetTypesSpan.lean#L90-L174

import Definitions.hex_78.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_FormalSeriesConditionsB1ToB4
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Definitions.hex_51.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SaturatedLowerSetSpanOfLowerSetTypesSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open scoped Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints

theorem Formalism.MainNotions.G.ColumnFamilies.saturatedLowerSetSpan_of_lowerSetTypesSpan (D : Formalism.BasicNotions.D7) (hN2 : LowerSetTypesSpan) : SaturatedLowerSetSpan D := by sorry
