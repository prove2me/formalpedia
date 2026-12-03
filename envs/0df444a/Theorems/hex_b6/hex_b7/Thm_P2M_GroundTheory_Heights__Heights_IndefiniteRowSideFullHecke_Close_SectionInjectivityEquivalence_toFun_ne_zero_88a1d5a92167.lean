-- Prove2me | Theorems.hex_b6.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionInjectivityEquivalence_toFun_ne_zero_88a1d5a92167
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionInjectivityEquivalence_toFun_ne_zero_88a1d5a92167
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T19:58:31.03527+00:00
-- url     : https://prove2.me/theorems/b6b76179-4626-5789-ad74-7a90774c8e1d
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Section Injectivity Equivalence to Fun ne zero 88a1d5a92167: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Section Injectivity Equivalence to Fun ne zero 88a1d5a92167 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Section Injectivity Equivalence to Fun ne zero 88a1d5a92167 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/LocalChangeOfVectorSpace.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/LocalChangeOfVectorSpace.lean#L34-L37

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_4c.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FunFieldEquivMemChartRingIff
import Definitions.hex_37.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_AddBlockEquivSymmChartRingMap
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
import Definitions.hex_64.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_OneBlockIdealEqComapProjIdeal
import Definitions.hex_6d.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_EvalConeChartMonomialNeZeroMore
import Definitions.hex_da.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PSectionSmall
import Definitions.hex_ab.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsFormOfMemChartRing
import Definitions.hex_cf.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_IsWeightedHomogeneousAeval
import Definitions.hex_b3.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_LocalChangeOfVectorSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (chartRingZ chartLat)
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SectionInjectivityEquivalence

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionInjectivityEquivalence_toFun_ne_zero_88a1d5a92167 {P : ArithVariety n} {a : ι → ℤ} (e : IntegralSection P a)
    (he : e.num ∉ P.ideal) : e.toFun ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«SectionInjectivityEquivalence».«toFun_ne_zero» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionInjectivityEquivalence_toFun_ne_zero_88a1d5a92167
