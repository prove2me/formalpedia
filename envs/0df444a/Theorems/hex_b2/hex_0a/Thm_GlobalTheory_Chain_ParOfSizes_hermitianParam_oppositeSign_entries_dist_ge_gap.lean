-- Prove2me | Theorems.hex_b2.hex_0a.Thm_GlobalTheory_Chain_ParOfSizes_hermitianParam_oppositeSign_entries_dist_ge_gap
-- name    : GlobalTheory.Chain.ParOfSizes.hermitianParam_oppositeSign_entries_dist_ge_gap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:03:02.072869+00:00
-- url     : https://prove2.me/theorems/b20affda-73d2-5c7a-9b08-3a9722b5734a
-- title:
--   Par Of Sizes: hermitian Param opposite Sign entries dist ge gap
-- statement:
--   The Par Of Sizes construction uses the hermitian Param opposite Sign entries dist ge gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermitianParamOppositeSignEntriesDistGeGap.lean#L38-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermitianParamOppositeSignEntriesDistGeGap.lean#L38-L79

import Mathlib
import Definitions.hex_d4.hex_db.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SignatureAndNodeGaps
import Definitions.hex_13.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainParIffStepGap
import Definitions.hex_b1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianParamOppositeSignEntriesDistGeGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.IndefR.Links Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.WeilSignShift (NcGapGt NcGapGe minSig lamS lamT StepGap)
open GlobalTheory.IndefiniteRowSideFullHecke.SignatureAndNodeGaps GlobalTheory.Chain.ItPairCompare
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.ParOfSizes
variable {R : Ranks} (P : HCParam R) {h₀ : ℝ}

theorem GlobalTheory.Chain.ParOfSizes.hermitianParam_oppositeSign_entries_dist_ge_gap (hg : ∀ (i : ℕ) (h : i + 1 < R.m), h₀ ≤ ((P.b ⟨i + 1, h⟩ - P.b ⟨i, by omega⟩ : ℚ) : ℝ))
    (j : ℕ) (x y : Idx R j) (hx : sgn R j x = false) (hy : sgn R j y = true) :
    h₀ ≤ |((val P j x - val P j y : ℚ) : ℝ)| := by sorry
