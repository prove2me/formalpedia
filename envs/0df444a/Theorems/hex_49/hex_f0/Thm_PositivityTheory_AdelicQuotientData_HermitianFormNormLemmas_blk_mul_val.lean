-- Prove2me | Theorems.hex_49.hex_f0.Thm_PositivityTheory_AdelicQuotientData_HermitianFormNormLemmas_blk_mul_val
-- name    : PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas.blk_mul_val
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T20:07:55.818599+00:00
-- url     : https://prove2.me/theorems/49f0c562-1244-5cfe-a524-fd92b089390b
-- title:
--   Hermitian Form Norm Lemmas: blk mul val
-- statement:
--   The Hermitian Form Norm Lemmas construction uses the blk mul val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/UnipotentBlockMeasure.lean#L85-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/UnipotentBlockMeasure.lean#L85-L103

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_c2.hex_80.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_UnipotentBlockMeasure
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
open PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
attribute [local instance] sc_GA
attribute [local instance] borel_GA
attribute [local instance] sf_adele
attribute [local instance] neg_adele
attribute [local instance] PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas.vec_sf PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas.vec_add PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas.vec_neg

theorem PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas.blk_mul_val (j : ℕ) (hj : j < k) (x : UnipotentBlockColumnIndex k j j → Ad E) (B : GA E k) (i c : Fin k) :
    (blkU x * B).val i c = B.val i c +
      (if h : (i : ℕ) < j then x ⟨(i, ⟨j, hj⟩), h, le_rfl, le_rfl⟩ else 0) * B.val ⟨j, hj⟩ c := by sorry
