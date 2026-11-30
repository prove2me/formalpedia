-- Prove2me | Theorems.hex_7b.hex_0a.Thm_GlobalTheory_TwistGoodCompare_goodPowers_congr
-- name    : GlobalTheory.TwistGoodCompare.goodPowers_congr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:12:52.590132+00:00
-- url     : https://prove2.me/theorems/7b0afc0a-12fe-51fc-b178-274d99aad2a0
-- title:
--   Twist Good Compare: good Powers congr
-- statement:
--   The Twist Good Compare construction uses the good Powers congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsThreePrimesOneModLeRpow.lean#L119-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsThreePrimesOneModLeRpow.lean#L119-L124

import Mathlib
import Definitions.hex_15.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ZmodTwoQuadraticNeZero
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_fb.hex_a8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GoodPairSystems
import Definitions.hex_fb.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationComapLtOne
import Definitions.hex_9b.hex_0b.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_NotGoodOfNoData
import Definitions.hex_69.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsThreePrimesOneModLeRpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.IndefiniteRowSideFullHecke.GoodPairSystems (TwDatum Twisted SameBelow SamePair LiesUnder TwistedPlaceSettings namedPrimes expDat GoodDatum GoodSystem
  recorded ExistsChoice WithToricIntegralityConstant FamTwGood TwGoodClosed)
open GlobalTheory GlobalTheory.TwistGoodCompare
variable {D : D7}

theorem GlobalTheory.TwistGoodCompare.goodPowers_congr {E : IntegralHeckeForms.XD D} {N0 S S'} {t : TwDatum D} (h : S t.1 = S' t.1)
    (hg : GoodPowers ⟨E, N0, S⟩ t) : GoodPowers ⟨E, N0, S'⟩ t := by sorry
