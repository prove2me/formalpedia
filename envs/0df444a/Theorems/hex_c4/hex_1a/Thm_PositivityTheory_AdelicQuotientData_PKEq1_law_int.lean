-- Prove2me | Theorems.hex_c4.hex_1a.Thm_PositivityTheory_AdelicQuotientData_PKEq1_law_int
-- name    : PositivityTheory.AdelicQuotientData.PKEq1.law_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:31:32.432577+00:00
-- url     : https://prove2.me/theorems/c41a78d4-2e14-5b67-b07c-03e39e5b73d7
-- title:
--   PKEq1: law int
-- statement:
--   The PKEq1 construction uses the law int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/KernelEqualityFirstOf.lean#L272-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/KernelEqualityFirstOf.lean#L272-L279

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_21.hex_db.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_KernelEqualityFirstOf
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
open PositivityTheory.AdelicQuotientData.PKEq1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
open scoped ValuativeRel
variable {w : Pl E}

theorem PositivityTheory.AdelicQuotientData.PKEq1.law_int (hk : 1 ≤ k) {κ : GL (Fin k) (w.adicCompletion E)} (hκ : κ ∈ GLnLocal.integralGL _ k)
    {m : ℤ} (hm : 0 ≤ m) (c : Fin k) :
    (GLnLocal.uniformizer (w.adicCompletion E) : w.adicCompletion E) ^ m * κ.val ⟨k - 1, by omega⟩ c ∈
      𝒪[w.adicCompletion E] := by sorry
