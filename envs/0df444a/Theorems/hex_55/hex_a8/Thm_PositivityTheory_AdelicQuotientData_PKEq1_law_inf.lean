-- Prove2me | Theorems.hex_55.hex_a8.Thm_PositivityTheory_AdelicQuotientData_PKEq1_law_inf
-- name    : PositivityTheory.AdelicQuotientData.PKEq1.law_inf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:31:11.078069+00:00
-- url     : https://prove2.me/theorems/55a8d3f4-4ec2-5725-bf1d-c9dde4602db2
-- title:
--   PKEq1: law inf
-- statement:
--   The PKEq1 construction uses the law inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/KernelEqualityFirstOf.lean#L341-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/KernelEqualityFirstOf.lean#L341-L342

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_21.hex_db.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_KernelEqualityFirstOf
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
open PositivityTheory.AdelicQuotientData.PKEq1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
open scoped ValuativeRel

theorem PositivityTheory.AdelicQuotientData.PKEq1.law_inf (hk : 1 ≤ k) (g : GA E k) (i : Fin k) : pInf E (lastRow g i) = (cInf g).val ⟨k - 1, by omega⟩ i := by sorry
