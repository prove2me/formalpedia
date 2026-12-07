-- Prove2me | Theorems.hex_c1.hex_a2.Thm_PositivityTheory_AdelicQuotientData_PKLt1_blkU_unipotent_zero
-- name    : PositivityTheory.AdelicQuotientData.PKLt1.blkU_unipotent_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:30:20.417616+00:00
-- url     : https://prove2.me/theorems/c1a23f4c-937a-5c58-b224-a8ad8dd9105a
-- title:
--   PKLt1: blk U unipotent zero
-- statement:
--   The PKLt1 construction uses the blk U unipotent zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/UnipotentZeroOfLevel.lean#L56-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/UnipotentZeroOfLevel.lean#L56-L70

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_a9.hex_5e.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_UnipotentZeroOfLevel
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
open PositivityTheory.AdelicQuotientData.PKLt1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {m k : ℕ}
omit [IsTotallyComplex E]

theorem PositivityTheory.AdelicQuotientData.PKLt1.blkU_unipotent_zero (x : UnipotentBlockColumnIndex m k k → Ad E) : UU 0 (blkU x : GA E m) := by sorry
