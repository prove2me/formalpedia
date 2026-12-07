-- Prove2me | Theorems.hex_7b.hex_2d.Thm_PositivityTheory_AdelicQuotientData_WeightInverseContinuity_keyW
-- name    : PositivityTheory.AdelicQuotientData.WeightInverseContinuity.keyW
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:30:19.807498+00:00
-- url     : https://prove2.me/theorems/7b2de794-6504-5e04-820c-8b61678374b9
-- title:
--   Weight Inverse Continuity: key W
-- statement:
--   The Weight Inverse Continuity construction uses the key W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/WeightInverseContinuity.lean#L136-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/WeightInverseContinuity.lean#L136-L167

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_2f.hex_be.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_WeightInverseContinuity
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
open PositivityTheory.AdelicQuotientData.WeightInverseContinuity
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]

theorem PositivityTheory.AdelicQuotientData.WeightInverseContinuity.keyW {K K2 r0 c : ℝ} (hK : 0 ≤ K) (hK2 : 0 ≤ K2) (hr0 : 0 < r0) (hc : 0 < c) :
    ∃ δ > 0, ∀ (f : GA E a → ℂ) (g : GA E a) (w : ℝ), f ∈ Sm E a → 0 ≤ w →
      (∀ Z, ∀ x ∈ Metric.ball (oneL E a) r0, ‖chart (lieD Z f) g x‖ ≤ K * w * ‖Z‖) →
      (∀ Y Z, ∀ x ∈ Metric.ball (oneL E a) r0, ‖chart (lieD Z (lieD Y f)) g x‖ ≤ K2 * w * ‖Y‖ * ‖Z‖) →
      ∀ M ∈ Metric.ball (oneL E a) δ,
        ‖chart f g M - chart f g (oneL E a) - fderiv ℝ (chart f g) (oneL E a) (M - oneL E a)‖ ≤
          c * w * ‖M - oneL E a‖ := by sorry
