-- Prove2me | Theorems.hex_bd.hex_5c.Thm_PositivityTheory_AdelicQuotientData_LogNormEstimates_msc
-- name    : PositivityTheory.AdelicQuotientData.LogNormEstimates.msc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:34:30.013532+00:00
-- url     : https://prove2.me/theorems/bd5cf4dd-8264-5ef9-b4e9-d0f91be2590d
-- title:
--   Log Norm Estimates: msc
-- statement:
--   The Log Norm Estimates construction uses the msc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/LogNormEstimates.lean#L48-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/LogNormEstimates.lean#L48-L49

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_80.hex_fe.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_LogNormEstimates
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
open PositivityTheory.AdelicQuotientData.LogNormEstimates
set_option synthInstance.maxHeartbeats 400000

theorem PositivityTheory.AdelicQuotientData.LogNormEstimates.msc {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ} :
    MeasurableSingletonClass (GA E k) := by sorry
