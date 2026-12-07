-- Prove2me | Theorems.hex_84.hex_78.Thm_PositivityTheory_AdelicQuotientData_primeSetTwoBounds_mul_blkU_apply
-- name    : PositivityTheory.AdelicQuotientData.primeSetTwoBounds.mul_blkU_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:39:52.844373+00:00
-- url     : https://prove2.me/theorems/8478217c-77bf-5f51-9538-87287453e9f5
-- title:
--   prime Set Two Bounds: mul blk U apply
-- statement:
--   The prime Set Two Bounds construction uses the mul blk U apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/PrimePairSetSecond.lean#L82-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/PrimePairSetSecond.lean#L82-L96

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_14.hex_a7.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_PrimePairSetSecond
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
open PositivityTheory.AdelicQuotientData.primeSetTwoBounds
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
variable {ψ : AddChar (Ad E) ℂ}

theorem PositivityTheory.AdelicQuotientData.primeSetTwoBounds.mul_blkU_apply {R : Type} [CommRing R] {j : ℕ} (M : Matrix (Fin k) (Fin k) R) (x : UnipotentBlockColumnIndex k j j → R)
    (i c : Fin k) : (M * (blkU x : GL (Fin k) R).val) i c =
      M i c + ∑ t : UnipotentBlockColumnIndex k j j, if t.1.2 = c then M i t.1.1 * x t else 0 := by sorry
