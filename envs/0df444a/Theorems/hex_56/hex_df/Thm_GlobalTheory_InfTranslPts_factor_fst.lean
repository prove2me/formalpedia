-- Prove2me | Theorems.hex_56.hex_df.Thm_GlobalTheory_InfTranslPts_factor_fst
-- name    : GlobalTheory.InfTranslPts.factor_fst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:30:51.429485+00:00
-- url     : https://prove2.me/theorems/56df85d2-42f2-59fd-bed8-b436e29ad965
-- title:
--   Inf Transl Pts: factor fst
-- statement:
--   The Inf Transl Pts construction uses the factor fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualNumberUnitTranslateEqIdFieldPoints.lean#L17-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualNumberUnitTranslateEqIdFieldPoints.lean#L17-L32

import Mathlib
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_6b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechGluingOfKodairaSpencerRelation
import Definitions.hex_54.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateUnique
import Definitions.hex_c6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisTranslateCoefficientsZero
import Definitions.hex_c2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompProdOfFn
import Definitions.hex_b5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LePreimageOfClosedPoint
import Definitions.hex_d5.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberUnitTranslateEqIdFieldPoints
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LogKS Formalism.L2.Pj
open MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.InfTranslPts

theorem GlobalTheory.InfTranslPts.factor_fst {S K : Type} [CommRing S] [Field K] (w : Sp K ⟶ Sp (DualNumber S)) :
    w = (w ≫ spMap (algebraMap S (DualNumber S))) ≫ spMap (TrivSqZeroExt.fstHom S S S).toRingHom := by sorry
