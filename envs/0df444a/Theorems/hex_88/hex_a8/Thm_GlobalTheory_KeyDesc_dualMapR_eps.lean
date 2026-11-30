-- Prove2me | Theorems.hex_88.hex_a8.Thm_GlobalTheory_KeyDesc_dualMapR_eps
-- name    : GlobalTheory.KeyDesc.dualMapR_eps
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:18:33.594138+00:00
-- url     : https://prove2.me/theorems/88a8b8d1-cab2-539a-a7d4-473e3e77a474
-- title:
--   Key Desc: dual Map R eps
-- statement:
--   The Key Desc construction uses the dual Map R eps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/KeyPBOfKeyViaField.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/KeyPBOfKeyViaField.lean#L32-L34

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_b1.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsIsLocalModelOfIntegral
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_f5.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyPBOfKeyViaField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyKa
open GlobalTheory GlobalTheory.KeyDesc
open GlobalTheory.KeyCancel

theorem GlobalTheory.KeyDesc.dualMapR_eps {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    Chart.dualMapR f DualNumber.eps = DualNumber.eps := by sorry
