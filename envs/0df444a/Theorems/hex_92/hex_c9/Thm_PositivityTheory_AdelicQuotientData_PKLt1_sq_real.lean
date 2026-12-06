-- Prove2me | Theorems.hex_92.hex_c9.Thm_PositivityTheory_AdelicQuotientData_PKLt1_sq_real
-- name    : PositivityTheory.AdelicQuotientData.PKLt1.sq_real
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:29:10.22222+00:00
-- url     : https://prove2.me/theorems/92c91326-df63-52ef-96ce-31f1bc6b7726
-- title:
--   PKLt1: sq real
-- statement:
--   The PKLt1 construction uses the sq real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/UnipotentZeroOfLevel.lean#L72-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/UnipotentZeroOfLevel.lean#L72-L91

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_a9.hex_5e.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_UnipotentZeroOfLevel
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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
open PositivityTheory.AdelicQuotientData.PKLt1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {m k : ℕ}

theorem PositivityTheory.AdelicQuotientData.PKLt1.sq_real {D C : ℝ} (hD : 0 < D) (M m : ℕ) (hm : 0 < m) :
    (C * min 1 (D ^ (-(m : ℝ)⁻¹)) ^ M) ^ 2 = C ^ 2 * min D D⁻¹ ^ ((M : ℝ) / m) * D ^ (-((M : ℝ) / m)) := by sorry
