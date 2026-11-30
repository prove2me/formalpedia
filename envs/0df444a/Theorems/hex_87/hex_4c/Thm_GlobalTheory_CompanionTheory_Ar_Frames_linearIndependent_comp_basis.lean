-- Prove2me | Theorems.hex_87.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_Frames_linearIndependent_comp_basis
-- name    : GlobalTheory.CompanionTheory.Ar.Frames.linearIndependent_comp_basis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:56:38.644292+00:00
-- url     : https://prove2.me/theorems/874c3fe1-189f-47ee-8034-cb5cd1bc3e14
-- title:
--   Frames: linear Independent comp basis
-- statement:
--   The Frames construction uses the linear Independent comp basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeSpanProjectionBound.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeSpanProjectionBound.lean#L13-L24

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ea.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeSpanProjectionBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Frames
open GlobalTheory.CompanionTheory.Ar
variable {Ω Ω₀ : Type} [Field Ω] [Field Ω₀] {i : Ω₀ →+* Ω} {Li Li₀ : Type} [AddCommGroup Li] [Module Ω Li]
  [AddCommGroup Li₀] [Module Ω₀ Li₀] {ι : Li₀ →+ Li}

theorem GlobalTheory.CompanionTheory.Ar.Frames.linearIndependent_comp_basis (h : IsExtOver i ι) {K : Type} (B : Module.Basis K Ω₀ Li₀) :
    LinearIndependent Ω fun k => ι (B k) := by sorry
