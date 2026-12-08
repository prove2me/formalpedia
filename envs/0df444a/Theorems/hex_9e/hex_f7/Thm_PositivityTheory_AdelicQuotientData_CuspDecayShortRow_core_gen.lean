-- Prove2me | Theorems.hex_9e.hex_f7.Thm_PositivityTheory_AdelicQuotientData_CuspDecayShortRow_core_gen
-- name    : PositivityTheory.AdelicQuotientData.CuspDecayShortRow.core_gen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:50:11.025482+00:00
-- url     : https://prove2.me/theorems/9ef740b1-7fe2-5978-9c30-280988e71e94
-- title:
--   Cusp Decay Short Row: core gen
-- statement:
--   The Cusp Decay Short Row construction uses the core gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/CuspDecayShortRow.lean#L316-L388
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/CuspDecayShortRow.lean#L316-L388

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_bf.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspRapidDecaySiegelGL
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_11.hex_4c.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_CuspDecayShortRow
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem PositivityTheory.AdelicQuotientData.CuspDecayShortRow.core_gen (hH : H0) (ha : 0 < a) (φ : Sm E a) (hφ : IsCuspForm φ)
    (hone : ∀ η : Fin a → E, η ≠ 0 → 1 ≤ ht (1 : GA E a) η)
    {ω : Set (GA E a)} (hω : IsCompact ω)
    (hωB : ω ⊆ (adelicBorel (K := E) (n := a) : Set (AdelicGLn.AdelicGL E a)))
    (hω1 : ∀ b ∈ ω, (GroundTheory.Global.IdeleGroup.ideleModule E (Matrix.GeneralLinearGroup.det b) : ℝ) = 1)
    {t : ℝ} (ht0 : 0 < t) {C1 C2 : Set (GA E a)} (h1 : IsCompact C1) (h2 : IsCompact C2) (F : GA E a → ℂ)
    (hdec : ∀ g (ξ : Fin a → E), ξ ≠ 0 → ∃ (b : GA E a) (r : Fin a → ℝ) (hr : ∀ i, 0 < r i) (kk xh : GA E a)
      (η : Fin a → E) (p q : GA E a) (y : GL (Fin a) (Cinf E)),
      b ∈ ω ∧ (∀ i j : Fin a, (j : ℕ) = i + 1 → t * r j ≤ r i) ∧ ∏ i, r i = 1 ∧
      kk ∈ (maxCompact (K := E) (n := a)) ∧
      F g = φ.1 (b * diagUnits a (fun i => posIdele (K := E) (r i) (hr i)) * kk) ∧ η ≠ 0 ∧ ht g ξ = ht xh η ∧
      p ∈ C1 ∧ q ∈ C2 ∧ xh * p * infGL E a y * q = 1 ∧
      (y = GeneralLinearGroup.map (pInf E) (diagUnits a (fun i => posIdele (K := E) (r i) (hr i)) : GA E a) ∨
       y = (GeneralLinearGroup.map (pInf E) (diagUnits a (fun i => posIdele (K := E) (r i) (hr i)) : GA E a))⁻¹)) :
    Dec F := by sorry
