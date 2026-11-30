-- Prove2me | Theorems.hex_97.hex_15.Thm_GlobalTheory_CompanionTheory_WedgeSpan_span_of_wedge_proportional
-- name    : GlobalTheory.CompanionTheory.WedgeSpan.span_of_wedge_proportional
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:25:35.261672+00:00
-- url     : https://prove2.me/theorems/97150f56-8c7c-4c4c-9849-d4a1f336368b
-- title:
--   Wedge Span: span of wedge proportional
-- statement:
--   The Wedge Span construction uses the span of wedge proportional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MemSpanOfIotaMultiProportional.lean#L5-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MemSpanOfIotaMultiProportional.lean#L5-L32

import Mathlib
import Definitions.hex_bd.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemSpanOfIotaMultiProportional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WedgeSpan

theorem GlobalTheory.CompanionTheory.WedgeSpan.span_of_wedge_proportional (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (n : ℕ)
    (b e : Fin n → V) (t : Ω) (he : LinearIndependent Ω e) (ht : t ≠ 0)
    (hbe : exteriorPower.ιMulti Ω n b = t • exteriorPower.ιMulti Ω n e) (i : Fin n) :
    b i ∈ Submodule.span Ω (Set.range e) := by sorry
