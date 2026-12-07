-- Prove2me | Theorems.hex_6f.hex_66.Thm_PositivityTheory_AdelicQuotientData_PKLt1_sq
-- name    : PositivityTheory.AdelicQuotientData.PKLt1.sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T20:15:11.284508+00:00
-- url     : https://prove2.me/theorems/6f66cefd-376e-57f4-951d-2a3ca8a496e9
-- title:
--   PKLt1: sq
-- statement:
--   The PKLt1 construction uses the sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/UnipotentZeroOfLevel.lean#L93-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/UnipotentZeroOfLevel.lean#L93-L120

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_a9.hex_5e.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_UnipotentZeroOfLevel
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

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

theorem PositivityTheory.AdelicQuotientData.PKLt1.sq (hK1 : K1) (hK5a : TransformsEmbedding) (hK5b : FourierSeriesColumn) (hK5c : ShortRowsEmbedding) (hk : 1 ≤ k) (hkm : k < m)
    {ψ : AddChar (Ad E) ℂ} (hψ : StdPsi ψ) {ι : GA E k →* GA E m} (hι : IsEmb ι) {φ : XB E m}
    (hφ : Good ψ (m - 1) (φ : GA E m → ℂ)) {M : ℕ} (hM : 1 ≤ M) (hdec : ∃ C : ℝ, ∀ g, ‖φ g‖ ≤ C * wt M g)
    (hD : ∀ g : GA E k, 0 < Dt g) :
    ∃ a ε C : ℝ, 0 < ε ∧ ∀ g, ∑' ξ : RowT E k k, ‖(fun g => pT ψ k (m - k) φ (ι g)) (ratGL E k (gam ξ) * g)‖ₑ ^ 2 ≤
      ENNReal.ofReal (C * min (Dt g) (Dt g)⁻¹ ^ ε * Dt g ^ (-a)) := by sorry
