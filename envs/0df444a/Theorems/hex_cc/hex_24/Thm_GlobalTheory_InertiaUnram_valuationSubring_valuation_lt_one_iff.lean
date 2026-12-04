-- Prove2me | Theorems.hex_cc.hex_24.Thm_GlobalTheory_InertiaUnram_valuationSubring_valuation_lt_one_iff
-- name    : GlobalTheory.InertiaUnram.valuationSubring_valuation_lt_one_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:37:36.883046+00:00
-- url     : https://prove2.me/theorems/cc24bb0a-1225-5d8f-a1d4-636421369c71
-- title:
--   Inertia Unram: valuation Subring valuation lt one iff
-- statement:
--   The Inertia Unram construction uses the valuation Subring valuation lt one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertiaFixedPosValuationDvdUniformiser.lean#L18-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertiaFixedPosValuationDvdUniformiser.lean#L18-L30

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_3c.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTransitiveOnValuationRings
import Definitions.hex_8c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardInertiaEqRamificationIdxOfPerfectResidueStatement
import Definitions.hex_d1.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationUniformizerIntegralClosureEqExpNegRamifStatement
import Definitions.hex_18.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeExpNegCardInertiaOfInertiaFixedStatement
import Definitions.hex_a3.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertiaFixedPosValuationDvdUniformiser
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open IsDedekindDomain
open GlobalTheory GlobalTheory.InertiaUnram

theorem GlobalTheory.InertiaUnram.valuationSubring_valuation_lt_one_iff {L : Type} [Field L] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) (x : L) : v.valuationSubring.valuation x < 1 ↔ v x < 1 := by sorry
