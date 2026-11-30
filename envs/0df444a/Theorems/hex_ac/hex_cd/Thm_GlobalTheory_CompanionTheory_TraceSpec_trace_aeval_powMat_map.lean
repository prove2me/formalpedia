-- Prove2me | Theorems.hex_ac.hex_cd.Thm_GlobalTheory_CompanionTheory_TraceSpec_trace_aeval_powMat_map
-- name    : GlobalTheory.CompanionTheory.TraceSpec.trace_aeval_powMat_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:25:48.24254+00:00
-- url     : https://prove2.me/theorems/accd55b4-3958-476e-af58-b99685c01f52
-- title:
--   Trace Spec: trace aeval pow Mat map
-- statement:
--   The Trace Spec construction uses the trace aeval pow Mat map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TraceIntegralSubringExtension.lean#L131-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TraceIntegralSubringExtension.lean#L131-L146

import Mathlib
import Definitions.hex_67.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TracePowerSumModEq
import Definitions.hex_1f.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TraceIntegralSubringExtension
import Theorems.hex_a6.hex_ad.Thm_GlobalTheory_TraceAeval_powMat_map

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

theorem GlobalTheory.CompanionTheory.TraceSpec.trace_aeval_powMat_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    {g : R[X]} (hg : g.Monic) (p : R[X]) :
    (aeval (powMat n (g.map f)) (p.map f)).trace = f (aeval (powMat n g) p).trace := by sorry
