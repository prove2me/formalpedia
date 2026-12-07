-- Prove2me | Theorems.hex_c6.hex_85.Thm_PositivityTheory_AdelicQuotientData_UnipotentMeasureProperties_last_row
-- name    : PositivityTheory.AdelicQuotientData.UnipotentMeasureProperties.last_row
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:28:42.891879+00:00
-- url     : https://prove2.me/theorems/c685a8c7-7654-5954-bbf4-51f402c584a6
-- title:
--   Unipotent Measure Properties: last row
-- statement:
--   The Unipotent Measure Properties construction uses the last row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/UnipotentMeasureProperties.lean#L215-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/UnipotentMeasureProperties.lean#L215-L229

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_49.hex_9b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_UnipotentMeasureProperties
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open PositivityTheory.AdelicQuotientData.UnipotentMeasureProperties
variable {R : Type} [CommRing R] {k : ℕ}
variable {E : Type} [Field E] [NumberField E] {k : ℕ}

theorem PositivityTheory.AdelicQuotientData.UnipotentMeasureProperties.last_row (hk : 1 ≤ k) (ξ : RowT E k k) (g : GA E k) :
    lastRow (ratGL E k (gam ξ) * g) = (fun i => algebraMap E (Ad E) (ξ.1 i)) ᵥ* g.val := by sorry
