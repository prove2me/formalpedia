-- Prove2me | Theorems.hex_5e.hex_1d.Thm_PositivityTheory_AdelicQuotientData_CuspDecayShortRow_siegel
-- name    : PositivityTheory.AdelicQuotientData.CuspDecayShortRow.siegel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T21:49:32.354112+00:00
-- url     : https://prove2.me/theorems/5e1d9025-eeb0-5567-98f8-c5d7aadfb825
-- title:
--   Cusp Decay Short Row: siegel
-- statement:
--   The Cusp Decay Short Row construction uses the siegel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/CuspDecayShortRow.lean#L198-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/CuspDecayShortRow.lean#L198-L277

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_bf.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspRapidDecaySiegelGL
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_11.hex_4c.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_CuspDecayShortRow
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
open PositivityTheory.AdelicQuotientData.CuspDecayShortRow
set_option linter.unusedSectionVars false
open GroundTheory.Global

theorem PositivityTheory.AdelicQuotientData.CuspDecayShortRow.siegel {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (ha : 0 < a)
    (hsc : ∀ s t, splitCentre E a (s + t) = splitCentre E a s * splitCentre E a t)
    (hcomm : ∀ t (g : GA E a), splitCentre E a t * g = g * splitCentre E a t) :
    ∃ ω : Set (GA E a), IsCompact ω ∧
      ω ⊆ (adelicBorel (K := E) (n := a) : Set (AdelicGLn.AdelicGL E a)) ∧
      (∀ b ∈ ω, (IdeleGroup.ideleModule E (Matrix.GeneralLinearGroup.det b) : ℝ) = 1) ∧ ∃ t : ℝ, 0 < t ∧
      ∀ g : GA E a, ∃ (γ : GL (Fin a) E) (c : ℝ) (b : GA E a) (r : Fin a → ℝ) (hr : ∀ i, 0 < r i) (kk : GA E a),
        b ∈ ω ∧ (∀ i j : Fin a, (j : ℕ) = i + 1 → t * r j ≤ r i) ∧ ∏ i, r i = 1 ∧
        kk ∈ (maxCompact (K := E) (n := a)) ∧
        ratGL E a γ * g = splitCentre E a c * (b * diagUnits a (fun i => posIdele (K := E) (r i) (hr i)) * kk) := by sorry
