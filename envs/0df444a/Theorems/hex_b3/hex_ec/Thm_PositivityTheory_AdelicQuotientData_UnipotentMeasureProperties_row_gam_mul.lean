-- Prove2me | Theorems.hex_b3.hex_ec.Thm_PositivityTheory_AdelicQuotientData_UnipotentMeasureProperties_row_gam_mul
-- name    : PositivityTheory.AdelicQuotientData.UnipotentMeasureProperties.row_gam_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:29:46.157827+00:00
-- url     : https://prove2.me/theorems/b3ec52d9-dcf2-511b-babf-c365b3ba2c18
-- title:
--   Unipotent Measure Properties: row gam mul
-- statement:
--   The Unipotent Measure Properties construction uses the row gam mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/UnipotentMeasureProperties.lean#L151-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/UnipotentMeasureProperties.lean#L151-L154

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_49.hex_9b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_UnipotentMeasureProperties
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

theorem PositivityTheory.AdelicQuotientData.UnipotentMeasureProperties.row_gam_mul {j : ℕ} (hjk : j ≤ k) {p : GL (Fin k) E} (hp : IsMir (j - 1) p) (ξ : RowT E k j)
    (i c : Fin k) (hi : (i : ℕ) + 1 = j) : (p * gam ξ).val i c = ξ.1 c := by sorry
