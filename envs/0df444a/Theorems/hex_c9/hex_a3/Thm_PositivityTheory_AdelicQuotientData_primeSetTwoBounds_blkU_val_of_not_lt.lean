-- Prove2me | Theorems.hex_c9.hex_a3.Thm_PositivityTheory_AdelicQuotientData_primeSetTwoBounds_blkU_val_of_not_lt
-- name    : PositivityTheory.AdelicQuotientData.primeSetTwoBounds.blkU_val_of_not_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:39:46.57749+00:00
-- url     : https://prove2.me/theorems/c9a33575-efa1-5a4f-849f-7908bf06a9ef
-- title:
--   prime Set Two Bounds: blk U val of not lt
-- statement:
--   The prime Set Two Bounds construction uses the blk U val of not lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/PrimePairSetSecond.lean#L24-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/PrimePairSetSecond.lean#L24-L32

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

theorem PositivityTheory.AdelicQuotientData.primeSetTwoBounds.blkU_val_of_not_lt {R : Type} [CommRing R] {r m : ℕ} (x : UnipotentBlockColumnIndex k r m → R) (i c : Fin k)
    (h : ¬ (i : ℕ) < c) : (blkU x : GL (Fin k) R).val i c = (1 : Matrix (Fin k) (Fin k) R) i c := by sorry
