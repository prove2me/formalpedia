-- Prove2me | Theorems.hex_d5.hex_47.Thm_PositivityTheory_AdelicQuotientData_ExponentialDecomposition_decomp
-- name    : PositivityTheory.AdelicQuotientData.ExponentialDecomposition.decomp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T20:21:02.453151+00:00
-- url     : https://prove2.me/theorems/d5474a45-8207-5a57-aa9a-3117e34ac3a2
-- title:
--   Exponential Decomposition: decomp
-- statement:
--   The Exponential Decomposition construction uses the decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/ExponentialDecomposition.lean#L162-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/ExponentialDecomposition.lean#L162-L214

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_27.hex_21.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ExponentialDecomposition
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp
import Theorems.hex_f2.hex_fe.Thm_GlobalTheory_LGrp_LeviDatum_decomp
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
open PositivityTheory.AdelicQuotientData.ExponentialDecomposition
variable {E : Type} [Field E] [NumberField E] {k : ℕ}

theorem PositivityTheory.AdelicQuotientData.ExponentialDecomposition.decomp (hG : jumpWindows.G0) {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
    (S T : Finset (Pl E)) : ∀ g : GA E k, (∀ w, w ∉ S → Iwasawa.iwasawaExponent _ k (cLoc w g) = 0) →
      (∀ w, w ∉ S → w ∉ T → cLoc w g ∈ GLnLocal.integralGL (w.adicCompletion E) k) →
      ∃ n g₀ κ : GA E k, UU 0 n ∧ InS S g₀ ∧ cInf κ = 1 ∧ (∀ w ∈ S, cLoc w κ = 1) ∧
        (∀ w, cLoc w κ ∈ GLnLocal.integralGL (w.adicCompletion E) k) ∧ g = n * g₀ * κ := by sorry
