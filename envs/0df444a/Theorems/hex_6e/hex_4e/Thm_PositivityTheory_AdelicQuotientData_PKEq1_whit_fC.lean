-- Prove2me | Theorems.hex_6e.hex_4e.Thm_PositivityTheory_AdelicQuotientData_PKEq1_whit_fC
-- name    : PositivityTheory.AdelicQuotientData.PKEq1.whit_fC
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T20:09:44.028805+00:00
-- url     : https://prove2.me/theorems/6e4eb8fe-93f7-536a-b7bc-64c802b21954
-- title:
--   PKEq1: whit f C
-- statement:
--   The PKEq1 construction uses the whit f C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/KernelEqualityFirstOf.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/KernelEqualityFirstOf.lean#L21-L26

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_21.hex_db.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_KernelEqualityFirstOf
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
open PositivityTheory.AdelicQuotientData.PKEq1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}

theorem PositivityTheory.AdelicQuotientData.PKEq1.whit_fC (hP2 : P2) (hP3 : P3) {ψ : AddChar (Ad E) ℂ} (hψ : StdPsi ψ) (φ : XB E k)
    (η : (Fin k → Ad E) → ℝ) (s : (Fin k → Ad E) → GA E k) (g : GA E k) :
    whit ψ (k - 1) (fC η s φ) g = (η (lastRow g) : ℂ) * Wh ψ φ (g * (s (lastRow g))⁻¹) := by sorry
