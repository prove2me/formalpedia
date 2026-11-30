-- Prove2me | Theorems.hex_af.hex_e6.Thm_GlobalTheory_CompanionTheory_TraceSpec_trace_aeval_matrix
-- name    : GlobalTheory.CompanionTheory.TraceSpec.trace_aeval_matrix
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:23:57.850898+00:00
-- url     : https://prove2.me/theorems/afe6188c-c4ed-4509-af3a-f03f54414fc9
-- title:
--   Trace Spec: trace aeval matrix
-- statement:
--   The Trace Spec construction uses the trace aeval matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TraceIntegralSubringExtension.lean#L80-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TraceIntegralSubringExtension.lean#L80-L84

import Mathlib
import Definitions.hex_67.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TracePowerSumModEq
import Definitions.hex_1f.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TraceIntegralSubringExtension
import Theorems.hex_a6.hex_ad.Thm_GlobalTheory_TraceAeval_powMat_map
import Theorems.hex_f9.hex_17.Thm_GlobalTheory_TraceAeval_trace_aeval_matrix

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

theorem GlobalTheory.CompanionTheory.TraceSpec.trace_aeval_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) C) (p : C[X]) :
    (aeval A p).trace = (A.charpoly.roots.map fun z => p.eval z).sum := by sorry
