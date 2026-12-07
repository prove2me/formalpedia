-- Prove2me | Theorems.hex_ae.hex_c1.Thm_PositivityTheory_AdelicQuotientData_LogBallEstimates_diffAt
-- name    : PositivityTheory.AdelicQuotientData.LogBallEstimates.diffAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:33:37.844816+00:00
-- url     : https://prove2.me/theorems/aec1e69e-53f2-5f24-bd60-2d130dc2983b
-- title:
--   Log Ball Estimates: diff At
-- statement:
--   The Log Ball Estimates construction uses the diff At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/LogBallEstimates.lean#L95-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/LogBallEstimates.lean#L95-L115

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_4c.hex_53.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_LogBallEstimates
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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
open PositivityTheory.AdelicQuotientData.LogBallEstimates
variable {X : Type*} [MeasurableSpace X]

theorem PositivityTheory.AdelicQuotientData.LogBallEstimates.diffAt (ν : Measure X) (D : X → ℝ) (hD : ∀ x, 0 < D x) (hDm : Measurable D) (F : X → ℂ)
    (hF : AEStronglyMeasurable F ν) (s₀ : ℂ) (r : ℝ) (hr : 0 < r) (g : X → ℝ) (hg : Integrable g ν)
    (h0 : ∀ᵐ x ∂ν, ‖F x‖ * D x ^ s₀.re ≤ g x)
    (hb : ∀ᵐ x ∂ν, ∀ s ∈ Metric.ball s₀ r, ‖F x‖ * D x ^ s.re * |Real.log (D x)| ≤ g x) :
    DifferentiableAt ℂ (fun s => ∫ x, F x * (D x : ℂ) ^ s ∂ν) s₀ := by sorry
