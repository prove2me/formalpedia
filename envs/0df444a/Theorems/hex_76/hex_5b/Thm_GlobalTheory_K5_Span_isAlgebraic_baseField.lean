-- Prove2me | Theorems.hex_76.hex_5b.Thm_GlobalTheory_K5_Span_isAlgebraic_baseField
-- name    : GlobalTheory.K5.Span.isAlgebraic_baseField
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:45:03.654701+00:00
-- url     : https://prove2.me/theorems/765b2a61-483e-4af4-bc49-9ebf70150aa8
-- title:
--   Span: is Algebraic base Field
-- statement:
--   The Span construction uses the is Algebraic base Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsQRootPolyOfFixedGeometricStabilizer.lean#L35-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsQRootPolyOfFixedGeometricStabilizer.lean#L35-L46

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_a5.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsQRootPolyOfFixedGeometricStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial IntermediateField
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.Span
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]

theorem GlobalTheory.K5.Span.isAlgebraic_baseField (h : IsClo p Ω) : Algebra.IsAlgebraic (baseField p Ω) Ω := by sorry
