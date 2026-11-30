-- Prove2me | Theorems.hex_50.hex_5e.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_frame_unmap
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.frame_unmap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:09:58.742796+00:00
-- url     : https://prove2.me/theorems/505ef3b9-f25c-43d9-a212-44c7cb4b8352
-- title:
--   Frame At: frame unmap
-- statement:
--   The Frame At construction uses the frame unmap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameMinorValuation.lean#L553-L562
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameMinorValuation.lean#L553-L562

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_95.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameChangeByUnitMatrix
import Definitions.hex_0a.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameMinorValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
open AlgebraicGeometry CategoryTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun

theorem GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.frame_unmap {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E E' : Type}
    [AddCommGroup E] [Module Ω E] [AddCommGroup E'] [Module Ω E'] {f : E →ₗ[Ω] E'} (hf : Function.Injective f)
    {L : Lat ξ E} {r : ℕ} {b : Fin r → E} {q : Cpt ξ} (h : (L.map f).IsFrameAt (fun a => f (b a)) q) :
    L.IsFrameAt b q := by sorry
