-- Prove2me | Theorems.hex_c9.hex_79.Thm_GlobalTheory_CompanionTheory_TraceSpec_trace_aeval_end
-- name    : GlobalTheory.CompanionTheory.TraceSpec.trace_aeval_end
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:23:24.404525+00:00
-- url     : https://prove2.me/theorems/c979b623-70e1-5216-9cd9-95f99557fb8a
-- title:
--   Trace Spec: trace aeval end
-- statement:
--   The Trace Spec construction uses the trace aeval end property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TraceIntegralSubringExtension.lean#L42-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TraceIntegralSubringExtension.lean#L42-L78

import Mathlib
import Definitions.hex_67.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TracePowerSumModEq
import Definitions.hex_1f.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TraceIntegralSubringExtension
import Theorems.hex_a6.hex_ad.Thm_GlobalTheory_TraceAeval_powMat_map
import Theorems.hex_56.hex_17.Thm_GlobalTheory_TraceAeval_trace_aeval_end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Module
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TraceSpec
open GlobalTheory.TraceAeval (powMat powMat_map)
variable {C : Type*} [Field C] [IsAlgClosed C]

theorem GlobalTheory.CompanionTheory.TraceSpec.trace_aeval_end {V : Type*} [AddCommGroup V] [Module C V] [Module.Finite C V]
    (f : Module.End C V) (p : C[X]) :
    LinearMap.trace C V (aeval f p) = (f.charpoly.roots.map fun z => p.eval z).sum := by sorry
