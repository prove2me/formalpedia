-- Prove2me | Theorems.hex_94.hex_f4.Thm_GlobalTheory_Chain_ParOfSizes_b_le_of_le
-- name    : GlobalTheory.Chain.ParOfSizes.b_le_of_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:01:38.835716+00:00
-- url     : https://prove2.me/theorems/94f48d6a-228d-5130-b300-08608538795f
-- title:
--   Par Of Sizes: b le of le
-- statement:
--   The Par Of Sizes construction uses the b le of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermitianParamOppositeSignEntriesDistGeGap.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermitianParamOppositeSignEntriesDistGeGap.lean#L17-L24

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

theorem GlobalTheory.Chain.ParOfSizes.b_le_of_le {i j : Fin R.m} (h : i.1 ≤ j.1) : P.b i ≤ P.b j := by sorry
