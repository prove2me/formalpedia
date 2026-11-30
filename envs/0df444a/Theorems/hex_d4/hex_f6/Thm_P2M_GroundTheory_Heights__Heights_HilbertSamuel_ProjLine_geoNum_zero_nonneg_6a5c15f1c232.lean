-- Prove2me | Theorems.hex_d4.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_geoNum_zero_nonneg_6a5c15f1c232
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_geoNum_zero_nonneg_6a5c15f1c232
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:16:08.557023+00:00
-- url     : https://prove2.me/theorems/d4f60dc9-d447-4117-9213-9e6379b33310
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Line geo Num zero nonneg 6a5c15f1c232: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Line geo Num zero nonneg 6a5c15f1c232
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Line geo Num zero nonneg 6a5c15f1c232 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Line geo Num zero nonneg 6a5c15f1c232 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsArith.lean#L497-L500
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsArith.lean#L497-L500

import Mathlib
import Definitions.hex_b6.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithRes
import Definitions.hex_65.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Objects
import Definitions.hex_ca.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsExamples
import Definitions.hex_db.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_PenHost
import Definitions.hex_a3.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_TargetSt
import Definitions.hex_f9.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AmpleSt
import Definitions.hex_a3.hex_6e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ProjDefs
import Definitions.hex_29.hex_02.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqZeroOfSecTraceMulEqZero
import Definitions.hex_62.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ExistsNatMulMemConeRingIntFin
import Definitions.hex_32.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_HSClosing
import Definitions.hex_46.hex_37.Def_ReciprocityTheory_GeometryOfNumbers_AsymptoticSequences_DefectSt
import Definitions.hex_28.hex_05.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_PenHSRes
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_00.hex_b8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMDefs
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics MeasureTheory
  Topology
noncomputable section
set_option linter.unusedSectionVars false
attribute [instance] HSMBlockDatum.meas HSMBlockDatum.borel
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjLine

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_geoNum_zero_nonneg_6a5c15f1c232 {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] (V : Ideal (MRing ι))
    (a : Fin 0 → K → ℤ) : 0 ≤ geoNum 0 V a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjLine».«geoNum_zero_nonneg» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_geoNum_zero_nonneg_6a5c15f1c232
