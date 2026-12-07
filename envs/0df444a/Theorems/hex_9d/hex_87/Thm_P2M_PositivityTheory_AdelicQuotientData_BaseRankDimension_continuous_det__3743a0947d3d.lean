-- Prove2me | Theorems.hex_9d.hex_87.Thm_P2M_PositivityTheory_AdelicQuotientData_BaseRankDimension_continuous_det__3743a0947d3d
-- name    : P2M_PositivityTheory_AdelicQuotientData_BaseRankDimension_continuous_det__3743a0947d3d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:26:14.967315+00:00
-- url     : https://prove2.me/theorems/9d877fff-2352-5d51-bbeb-dc718980a4d3
-- title:
--   P2 M Positivity Theory Adelic Quotient Data Base Rank Dimension continuous det  3743a0947d3d: P2 M Positivity Theory Adelic Quotient Data Base Rank Dimension continuous det  3743a0947d3d
-- statement:
--   The P2 M Positivity Theory Adelic Quotient Data Base Rank Dimension continuous det  3743a0947d3d construction uses the P2 M Positivity Theory Adelic Quotient Data Base Rank Dimension continuous det  3743a0947d3d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/BaseRankDimension.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/BaseRankDimension.lean#L29-L36

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_55.hex_0f.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundAdic
import Definitions.hex_14.hex_8e.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_BaseRankDimension
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.BaseRankDimension
open scoped ValuativeRel
variable {E : Type} [Field E] [NumberField E] {k : ℕ}

theorem P2M_PositivityTheory_AdelicQuotientData_BaseRankDimension_continuous_det__3743a0947d3d : Continuous (GeneralLinearGroup.det : GA E k → (Ad E)ˣ) := by sorry

alias «PositivityTheory».«AdelicQuotientData».«BaseRankDimension».«continuous_det'» := P2M_PositivityTheory_AdelicQuotientData_BaseRankDimension_continuous_det__3743a0947d3d
