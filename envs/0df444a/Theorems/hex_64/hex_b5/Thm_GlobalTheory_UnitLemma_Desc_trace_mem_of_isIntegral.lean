-- Prove2me | Theorems.hex_64.hex_b5.Thm_GlobalTheory_UnitLemma_Desc_trace_mem_of_isIntegral
-- name    : GlobalTheory.UnitLemma.Desc.trace_mem_of_isIntegral
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:14:56.377258+00:00
-- url     : https://prove2.me/theorems/64b52a1b-c9eb-544d-b2c2-f592d6454eab
-- title:
--   Desc: trace mem of is Integral
-- statement:
--   The Desc construction uses the trace mem of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteStableLatticesDifferenceTermNeZero.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteStableLatticesDifferenceTermNeZero.lean#L46-L48

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_bc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DltEqZero
import Definitions.hex_19.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLatticesIdempotentPositionBoundedStatement
import Definitions.hex_a0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLatticeIdempotentPositionInvolutionStableStatement
import Definitions.hex_a8.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteStableLatticesDifferenceTermNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Desc
open GlobalTheory.UnitLemma Polynomial Classical
variable {K : UQ} (B : InvAlg K)

theorem GlobalTheory.UnitLemma.Desc.trace_mem_of_isIntegral (x : B.A) (hx : IsIntegral K.O x) :
    Algebra.trace K.E B.A x ∈ (algebraMap K.O K.E).range := by sorry
