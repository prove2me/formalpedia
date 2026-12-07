-- Prove2me | Theorems.hex_c8.hex_9e.Thm_PositivityTheory_AdelicQuotientData_HeightBoundSetup_le_exp_neg_mul
-- name    : PositivityTheory.AdelicQuotientData.HeightBoundSetup.le_exp_neg_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:24:00.77229+00:00
-- url     : https://prove2.me/theorems/c89ec0a8-c474-53d1-b905-856f9a15ac3a
-- title:
--   Height Bound Setup: le exp neg mul
-- statement:
--   The Height Bound Setup construction uses the le exp neg mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/HeightBoundSetup.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/HeightBoundSetup.lean#L42-L43

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_e8.hex_99.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_HeightBoundSetup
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
open PositivityTheory.AdelicQuotientData.HeightBoundSetup
variable {G Γ : Type*} [MeasurableSpace G]

theorem PositivityTheory.AdelicQuotientData.HeightBoundSetup.le_exp_neg_mul {c a x y : ℝ} : y ≤ Real.exp (c * -a) * x ↔ Real.exp (c * a) * y ≤ x := by sorry
