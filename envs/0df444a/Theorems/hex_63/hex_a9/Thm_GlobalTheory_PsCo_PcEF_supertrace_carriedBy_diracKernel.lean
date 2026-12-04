-- Prove2me | Theorems.hex_63.hex_a9.Thm_GlobalTheory_PsCo_PcEF_supertrace_carriedBy_diracKernel
-- name    : GlobalTheory.PsCo.PcEF.supertrace_carriedBy_diracKernel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:45:24.232744+00:00
-- url     : https://prove2.me/theorems/63a9b6b4-5a49-5f58-b3bb-00225c72ce6d
-- title:
--   Pc EF: supertrace carried By dirac Kernel
-- statement:
--   The Pc EF construction uses the supertrace carried By dirac Kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupertraceCarriedByDiracKernel.lean#L15-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupertraceCarriedByDiracKernel.lean#L15-L81

import Mathlib
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_1c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupertraceCarriedByDiracKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
open GlobalTheory.PsCo.Pc1 (Mat)
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF
open GlobalTheory.PsCo.PcEG
set_option maxHeartbeats 1000000

theorem GlobalTheory.PsCo.PcEF.supertrace_carriedBy_diracKernel : StrKer := by sorry
