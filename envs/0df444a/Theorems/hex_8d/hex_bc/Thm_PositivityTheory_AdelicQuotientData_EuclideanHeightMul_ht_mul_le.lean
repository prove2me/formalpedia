-- Prove2me | Theorems.hex_8d.hex_bc.Thm_PositivityTheory_AdelicQuotientData_EuclideanHeightMul_ht_mul_le
-- name    : PositivityTheory.AdelicQuotientData.EuclideanHeightMul.ht_mul_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:30:08.058487+00:00
-- url     : https://prove2.me/theorems/8dbc7d1f-76a2-5c55-a865-abd435774ed0
-- title:
--   Euclidean Height Mul: ht mul le
-- statement:
--   The Euclidean Height Mul construction uses the ht mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/EuclideanHeightMul.lean#L95-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/EuclideanHeightMul.lean#L95-L128

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_6a.hex_8d.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_EuclideanHeightMul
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
open PositivityTheory.AdelicQuotientData.EuclideanHeightMul
open GroundTheory.Automorphic
variable {E : Type} [Field E] [NumberField E] {k : ℕ}

theorem PositivityTheory.AdelicQuotientData.EuclideanHeightMul.ht_mul_le (hDpos : ∀ g : GA E k, 0 < Dt g) (hDmul : ∀ g h : GA E k, Dt (g * h) = Dt g * Dt h)
    (hDcont : Continuous (Dt : GA E k → ℝ)) {r : ℝ} (hr : 1 < r) :
    ∃ U ∈ 𝓝 (1 : GA E k), ∀ c ∈ U, ∀ g ξ, ξ ≠ 0 → ht (g * c) ξ ≤ r * ht g ξ := by sorry
