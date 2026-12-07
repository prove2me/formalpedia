-- Prove2me | Theorems.hex_57.hex_f5.Thm_PositivityTheory_AdelicQuotientData_primePairSetFirst_colT_rat
-- name    : PositivityTheory.AdelicQuotientData.primePairSetFirst.colT_rat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:40:11.581544+00:00
-- url     : https://prove2.me/theorems/57f51b0b-9bc7-5c5e-a811-edc093fcd949
-- title:
--   prime Pair Set First: col T rat
-- statement:
--   The prime Pair Set First construction uses the col T rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/PrimePairSetFirst.lean#L74-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/PrimePairSetFirst.lean#L74-L97

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_ad.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerCoefficientRationalMirabolicMulStatement
import Definitions.hex_42.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousQuotientAveragePeriodicFamilyStatement
import Definitions.hex_93.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageTranslateInvariantStatement
import Definitions.hex_b6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColumnWhittakerTransformKeepsLaterLaw
import Definitions.hex_cc.hex_e8.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_PrimePairSetFirst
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
open PositivityTheory.AdelicQuotientData.primePairSetFirst
variable {E : Type} [Field E] [NumberField E] {k : ℕ} {ψ : AddChar (Ad E) ℂ}

theorem PositivityTheory.AdelicQuotientData.primePairSetFirst.colT_rat (hψ : StdPsi ψ) (m : ℕ) (hmk : m + 1 < k) (f : GA E k → ℂ) (hc : Continuous f)
    (hl : ∀ γ : GL (Fin k) E, IsMir (m + 1) γ → ∀ g, f (ratGL E k γ * g) = f g)
    (γ : GL (Fin k) E) (hγ : IsMir (m + 1) γ) (g : GA E k) :
    colT ψ (m + 1) f (ratGL E k γ * g) = coefF ψ (m + 1) (fun t => γ.val ⟨m, by omega⟩ t.1.1) f g := by sorry
