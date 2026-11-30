-- Prove2me | Theorems.hex_d2.hex_db.Thm_Formalism_MainNotions_G_ColumnFamilies_standardWord_mem_isotypicSumInitialLetters
-- name    : Formalism.MainNotions.G.ColumnFamilies.standardWord_mem_isotypicSumInitialLetters
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:01:39.886799+00:00
-- url     : https://prove2.me/theorems/d2db11e6-c2ca-595b-9cd2-5aaecfb8a616
-- title:
--   Column Families: standard Word mem isotypic Sum Initial Letters
-- statement:
--   The Column Families construction uses the standard Word mem isotypic Sum Initial Letters property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/IsotypicSumInfStandardWordsOutsideEqBot.lean#L71-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/IsotypicSumInfStandardWordsOutsideEqBot.lean#L71-L77

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_78.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_FormalSeriesConditionsB1ToB4
import Definitions.hex_7e.hex_42.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_IsotypicSumInfStandardWordsOutsideEqBot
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints Formalism.MainNotions.LemmaBAlt
variable (D : Formalism.BasicNotions.D7) (F : Type) [Field F] [CharZero F] {N m : ℕ} (LL : Letters (Fin N)) (i : Fin (N + 1))
  (pi : Set (Fin m → ℤ))
include D

theorem Formalism.MainNotions.G.ColumnFamilies.standardWord_mem_isotypicSumInitialLetters (hpi : DomLowerSet pi) {b : Fin N → ℕ} (P : PPath m N LL b) (I : ℤ → Finset (Fin m))
    (hI : IsSt P.mu I) (hp : P.mu i ∈ pi) : Psi F P.mu I ∈ isotypicSumInitialLetters F LL i pi := by sorry
