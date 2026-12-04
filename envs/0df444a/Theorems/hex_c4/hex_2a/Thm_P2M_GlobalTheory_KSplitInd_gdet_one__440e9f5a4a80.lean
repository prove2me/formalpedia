-- Prove2me | Theorems.hex_c4.hex_2a.Thm_P2M_GlobalTheory_KSplitInd_gdet_one__440e9f5a4a80
-- name    : P2M_GlobalTheory_KSplitInd_gdet_one__440e9f5a4a80
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:48:58.461648+00:00
-- url     : https://prove2.me/theorems/c42ad5d2-1533-5350-95ba-a87e42c72fab
-- title:
--   P2 M Global Theory KSplit Ind gdet one  440e9f5a4a80: P2 M Global Theory KSplit Ind gdet one  440e9f5a4a80
-- statement:
--   The P2 M Global Theory KSplit Ind gdet one  440e9f5a4a80 construction uses the P2 M Global Theory KSplit Ind gdet one  440e9f5a4a80 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntertwiningMapIntoInducedLeft.lean#L45-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntertwiningMapIntoInducedLeft.lean#L45-L45

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_be.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenStabilizerSchwartzBruhat
import Definitions.hex_c9.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwiningMapIntoInducedLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit
noncomputable section
open GlobalTheory GlobalTheory.KSplitInd
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {A A' D : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype D] [DecidableEq D]

theorem P2M_GlobalTheory_KSplitInd_gdet_one__440e9f5a4a80 : gdet (1 : GL D k) = 1 := by sorry

alias «GlobalTheory».«KSplitInd».«gdet_one'» := P2M_GlobalTheory_KSplitInd_gdet_one__440e9f5a4a80
