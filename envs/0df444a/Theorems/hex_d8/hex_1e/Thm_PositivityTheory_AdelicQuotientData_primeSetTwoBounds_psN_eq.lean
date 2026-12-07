-- Prove2me | Theorems.hex_d8.hex_1e.Thm_PositivityTheory_AdelicQuotientData_primeSetTwoBounds_psN_eq
-- name    : PositivityTheory.AdelicQuotientData.primeSetTwoBounds.psN_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:29:54.149333+00:00
-- url     : https://prove2.me/theorems/d81e5439-2314-558c-b0b5-7a4dc0480a2c
-- title:
--   prime Set Two Bounds: ps N eq
-- statement:
--   The prime Set Two Bounds construction uses the ps N eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/PrimePairSetSecond.lean#L191-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/PrimePairSetSecond.lean#L191-L191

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

theorem PositivityTheory.AdelicQuotientData.primeSetTwoBounds.psN_eq (u : GA E k) : psN ψ u = ψ (sd u) := by sorry
