-- Prove2me | Theorems.hex_8c.hex_2f.Thm_PositivityTheory_AdelicQuotientData_CuspDecayShortRow_diag_eq_infGL
-- name    : PositivityTheory.AdelicQuotientData.CuspDecayShortRow.diag_eq_infGL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:49:43.46149+00:00
-- url     : https://prove2.me/theorems/8c2f3cce-4ead-5d7e-9fa2-ed8208e2d8fe
-- title:
--   Cusp Decay Short Row: diag eq inf GL
-- statement:
--   The Cusp Decay Short Row construction uses the diag eq inf GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/CuspDecayShortRow.lean#L51-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/CuspDecayShortRow.lean#L51-L62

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
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
variable {a : ℕ}

theorem PositivityTheory.AdelicQuotientData.CuspDecayShortRow.diag_eq_infGL (r : Fin a → ℝ) (hr : ∀ i, 0 < r i) :
    (diagUnits a (fun i => posIdele (K := E) (r i) (hr i)) : GA E a) =
      infGL E a (GeneralLinearGroup.map (pInf E) (diagUnits a (fun i => posIdele (K := E) (r i) (hr i)) : GA E a)) := by sorry
