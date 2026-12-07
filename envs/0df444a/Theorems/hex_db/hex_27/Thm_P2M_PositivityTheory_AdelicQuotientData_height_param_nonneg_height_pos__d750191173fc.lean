-- Prove2me | Theorems.hex_db.hex_27.Thm_P2M_PositivityTheory_AdelicQuotientData_height_param_nonneg_height_pos__d750191173fc
-- name    : P2M_PositivityTheory_AdelicQuotientData_height_param_nonneg_height_pos__d750191173fc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:24:00.038263+00:00
-- url     : https://prove2.me/theorems/db270faf-4b6d-58d0-8bdf-51c158071481
-- title:
--   P2 M Positivity Theory Adelic Quotient Data height param nonneg height pos  d750191173fc: P2 M Positivity Theory Adelic Quotient Data height param nonneg height pos  d750191173fc
-- statement:
--   The P2 M Positivity Theory Adelic Quotient Data height param nonneg height pos  d750191173fc construction uses the P2 M Positivity Theory Adelic Quotient Data height param nonneg height pos  d750191173fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/HeightParamNonneg.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/HeightParamNonneg.lean#L19-L21

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_70.hex_a1.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_HeightParamNonneg
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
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
open PositivityTheory.AdelicQuotientData.height_param_nonneg
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}

theorem P2M_PositivityTheory_AdelicQuotientData_height_param_nonneg_height_pos__d750191173fc (g : GA E k) {ξ : Fin k → E} (hξ : ξ ≠ 0) : 0 < height g ξ := by sorry

alias «PositivityTheory».«AdelicQuotientData».«height_param_nonneg».«height_pos'» := P2M_PositivityTheory_AdelicQuotientData_height_param_nonneg_height_pos__d750191173fc
