-- Prove2me | Theorems.hex_63.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_frame_of_cols
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.frame_of_cols
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:10:29.302373+00:00
-- url     : https://prove2.me/theorems/6372e7b4-4e06-4f1d-8add-8db321f96106
-- title:
--   Frame At: frame of cols
-- statement:
--   The Frame At construction uses the frame of cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameMinorValuation.lean#L152-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameMinorValuation.lean#L152-L215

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

theorem GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.frame_of_cols {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E : Type}
    [AddCommGroup E] [Module Ω E] {κ : Type} {x : κ → Ω} {L : Lat ξ E} {r n m : ℕ} {φ : Fin n → Module.Dual Ω E}
    (hg : IsTwistGen ξ x L m φ) {q : Cpt ξ} {c : κ} (hc : InChart ξ x c q) {b e : Fin r → E}
    (hb : L.IsFrameAt b q) (he : LinearIndependent Ω e)
    (hs : Submodule.span Ω (Set.range e) = Submodule.span Ω (Set.range b)) {T : Matrix (Fin r) (Fin r) Ω}
    (hT : ColFac (regAt ξ q) (Matrix.of (fun j a => φ j (e a)) * T) (x c ^ m)) :
    L.IsFrameAt (colFrame e T) q := by sorry
