-- Prove2me | Theorems.hex_bb.hex_e1.Thm_Formalism_MainNotions_G_ColumnFamilies_standardWordsWeightOutside_multidegreeProj
-- name    : Formalism.MainNotions.G.ColumnFamilies.standardWordsWeightOutside_multidegreeProj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:01:40.843137+00:00
-- url     : https://prove2.me/theorems/bbe12c59-842e-5671-9e97-5bce07591d69
-- title:
--   Column Families: standard Words Weight Outside multidegree Proj
-- statement:
--   The Column Families construction uses the standard Words Weight Outside multidegree Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/IsotypicSumInfStandardWordsOutsideEqBot.lean#L87-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/IsotypicSumInfStandardWordsOutsideEqBot.lean#L87-L102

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

theorem Formalism.MainNotions.G.ColumnFamilies.standardWordsWeightOutside_multidegreeProj (b : Fin N → ℕ) (x : MvPolynomial (Fin N × Fin m) F) (hx : x ∈ standardWordsWeightOutside F LL i pi) :
    polProj F b x ∈ Submodule.span F {H | ∃ P : PPath m N LL b, ∃ I : ℤ → Finset (Fin m),
      IsSt P.mu I ∧ P.mu i ∉ pi ∧ H = Psi F P.mu I} := by sorry
