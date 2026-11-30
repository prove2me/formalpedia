-- Prove2me | Theorems.hex_a0.hex_0c.Thm_GlobalTheory_ArcFlow_eq_zero_of_trace_mul
-- name    : GlobalTheory.ArcFlow.eq_zero_of_trace_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:29:34.710181+00:00
-- url     : https://prove2.me/theorems/a00cba1e-af0b-5147-97d7-64ed15036020
-- title:
--   Arc Flow: eq zero of trace mul
-- statement:
--   The Arc Flow construction uses the eq zero of trace mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/EqZeroOfTraceLattice.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/EqZeroOfTraceLattice.lean#L16-L18

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_0e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsIntegralDiscrMulOfTraceInt
import Definitions.hex_1a.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianTraceFormVanishing
import Definitions.hex_61.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfTraceLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing GlobalTheory.ArcQ
open GlobalTheory GlobalTheory.ArcFlow
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.ArcFlow.eq_zero_of_trace_mul (z : E) (h : ∀ β : 𝓞 E, Algebra.trace ℚ E ((β : E) * z) = 0) : z = 0 := by sorry
