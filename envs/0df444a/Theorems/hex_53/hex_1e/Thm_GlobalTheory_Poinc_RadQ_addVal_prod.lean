-- Prove2me | Theorems.hex_53.hex_1e.Thm_GlobalTheory_Poinc_RadQ_addVal_prod
-- name    : GlobalTheory.Poinc.RadQ.addVal_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:56:27.105606+00:00
-- url     : https://prove2.me/theorems/531e2d58-266e-5474-a8bd-a1e1bab8b44a
-- title:
--   Rad Q: add Val prod
-- statement:
--   The Rad Q construction uses the add Val prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierMonomialMemRadicalExtendedMaximalIdeal.lean#L98-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierMonomialMemRadicalExtendedMaximalIdeal.lean#L98-L103

import Definitions.hex_8f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMemberP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_d1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeastVectorUniqueInClassModStatement
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_87.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierMonomialMemRadicalExtendedMaximalIdeal
import Theorems.hex_4f.hex_db.Thm_Formalism_LatticeIndexTer_LatticeIndexDeterminant_addVal_prod
import Theorems.hex_c2.hex_59.Thm_GlobalTheory_AdditiveValuationProduct_addVal_prod
import Theorems.hex_fa.hex_35.Thm_GlobalTheory_LengthQuotientSpanValuation_addVal_prod
import Theorems.hex_30.hex_74.Thm_GlobalTheory_LengthQuotientValuationDet_addVal_prod
import Theorems.hex_d6.hex_65.Thm_GlobalTheory_RelativeLengthSpanDet_addVal_prod
import Theorems.hex_49.hex_89.Thm_ReciprocityTheory_MultiplicativeHeights_addVal_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.RadQ
open IsDiscreteValuationRing
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

theorem GlobalTheory.Poinc.RadQ.addVal_prod {J : Type*} (S : Finset J) (f : J → R) :
    addVal R (∏ i ∈ S, f i) = ∑ i ∈ S, addVal R (f i) := by sorry
