-- Prove2me | Theorems.hex_6b.hex_0a.Thm_GlobalTheory_CompanionTheory_Ar_FlagGr_span_inf_step
-- name    : GlobalTheory.CompanionTheory.Ar.FlagGr.span_inf_step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:33:11.13109+00:00
-- url     : https://prove2.me/theorems/6b0a7c09-be31-50e8-b5f7-c8b6e462e849
-- title:
--   Flag Gr: span inf step
-- statement:
--   The Flag Gr construction uses the span inf step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EtaleSpaceCohomologyEqZeroOfSimplicialRowExact.lean#L63-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EtaleSpaceCohomologyEqZeroOfSimplicialRowExact.lean#L63-L77

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_b8.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EtaleSpaceCohomologyEqZeroOfSimplicialRowExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.FlagGr
variable {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E] {r : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.FlagGr.span_inf_step (R : Subring Ω) {b : Fin r → E} (hb : LinearIndependent Ω b) (s : ℕ) :
    Submodule.span R (Set.range b) ⊓ (flagStep Ω b s).restrictScalars R =
      Submodule.span R (b '' {k | (k : ℕ) < s}) := by sorry
