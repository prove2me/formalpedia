-- Prove2me | Theorems.hex_6e.hex_05.Thm_GlobalTheory_UnipNormalTrace_isNilpotent_of_trace_pow_eq_zero
-- name    : GlobalTheory.UnipNormalTrace.isNilpotent_of_trace_pow_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:43:30.671415+00:00
-- url     : https://prove2.me/theorems/6e052dcf-4c6e-523e-8415-0457c9d5b8ed
-- title:
--   Unip Normal Trace: is Nilpotent of trace pow eq zero
-- statement:
--   The Unip Normal Trace construction uses the is Nilpotent of trace pow eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaDistributionHeisenbergInvariant.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaDistributionHeisenbergInvariant.lean#L12-L21

import Mathlib
import Definitions.hex_21.hex_e0.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_UniNilp
import Definitions.hex_f4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsNilpotentOfTracePow
import Definitions.hex_45.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceMulEq
import Definitions.hex_0c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionHeisenbergInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnipNormalTrace
open Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem GlobalTheory.UnipNormalTrace.isNilpotent_of_trace_pow_eq_zero {K : Type} [Field K] [CharZero K] {V : Type}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : Module.End K V)
    (h : ∀ k, 1 ≤ k → LinearMap.trace K V (f ^ k) = 0) : IsNilpotent f := by sorry
