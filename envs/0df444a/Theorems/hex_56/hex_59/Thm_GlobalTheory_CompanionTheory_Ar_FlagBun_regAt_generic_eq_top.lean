-- Prove2me | Theorems.hex_56.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_regAt_generic_eq_top
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.regAt_generic_eq_top
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:32:44.711946+00:00
-- url     : https://prove2.me/theorems/5659eaf8-1644-43ee-b95a-0b64c2e479ed
-- title:
--   Flag Bun: reg At generic eq top
-- statement:
--   The Flag Bun construction uses the reg At generic eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FrameViaTwistedGenerators.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FrameViaTwistedGenerators.lean#L10-L16

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_aa.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameViaTwistedGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.regAt_generic_eq_top {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
    (hg : IsCptGen ξ) (a : Ω) : a ∈ regAt ξ ⟨genPt ξ, specializes_rfl⟩ := by sorry
