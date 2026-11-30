-- Prove2me | Theorems.hex_79.hex_25.Thm_Formalism_MainNotions_G_ColumnFamilies_span_standard_words_eq
-- name    : Formalism.MainNotions.G.ColumnFamilies.span_standard_words_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:03:04.541428+00:00
-- url     : https://prove2.me/theorems/79250ae8-9670-5ee3-a298-9aa64fa20fbc
-- title:
--   Column Families: span standard words eq
-- statement:
--   The Column Families construction uses the span standard words eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SaturatedLowerSetSpanOfLowerSetTypesSpan.lean#L67-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SaturatedLowerSetSpanOfLowerSetTypesSpan.lean#L67-L76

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
variable {O : Type} [CommRing O] {N n : ℕ} (LL : Letters (Fin N)) (B : Fin N → ℕ)

theorem Formalism.MainNotions.G.ColumnFamilies.span_standard_words_eq (R : Type) [CommRing R] (cond : PPath n N LL B → Prop) :
    Submodule.span R {G | ∃ P : PPath n N LL B, ∃ I, IsSt P.mu I ∧ cond P ∧ G = Psi R P.mu I} =
      Submodule.span R (wd LL B R '' {x | cond x.1.1}) := by sorry
