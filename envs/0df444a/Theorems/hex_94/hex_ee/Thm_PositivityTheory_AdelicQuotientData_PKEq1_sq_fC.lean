-- Prove2me | Theorems.hex_94.hex_ee.Thm_PositivityTheory_AdelicQuotientData_PKEq1_sq_fC
-- name    : PositivityTheory.AdelicQuotientData.PKEq1.sq_fC
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:29:08.16547+00:00
-- url     : https://prove2.me/theorems/94ee30ff-0549-5b83-b842-1e65a5202416
-- title:
--   PKEq1: sq f C
-- statement:
--   The PKEq1 construction uses the sq f C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/KernelEqualityFirstOf.lean#L35-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/KernelEqualityFirstOf.lean#L35-L142

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_21.hex_db.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_KernelEqualityFirstOf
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
open PositivityTheory.AdelicQuotientData.PKEq1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}

theorem PositivityTheory.AdelicQuotientData.PKEq1.sq_fC (hD0 : D0) (hP2 : P2) (hG5t : RowsInCompactSet) (hK1 : K1) (hk : 1 ≤ k) {ψ : AddChar (Ad E) ℂ}
    {S : Finset (Pl E)} {U : Set (GA E k)} {φ : XB E k} {η : (Fin k → Ad E) → ℝ} {s : (Fin k → Ad E) → GA E k}
    (hcut : Cut ψ S U φ η s) (hinv : RatInv (φ : GA E k → ℂ)) (hdec : ∃ C : ℝ, ∀ g, ‖φ g‖ ≤ C * wt (k + 1) g) :
    ∃ a ε C : ℝ, 0 < ε ∧ ∀ g, ∑' ξ : RowT E k k, ‖fC η s φ (ratGL E k (gam ξ) * g)‖ₑ ^ 2 ≤
      ENNReal.ofReal (C * min (Dt g) (Dt g)⁻¹ ^ ε * Dt g ^ (-a)) := by sorry
