-- Prove2me | Theorems.hex_82.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_exists_left_inv
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.exists_left_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:11:00.57027+00:00
-- url     : https://prove2.me/theorems/82d87f56-5bbc-4587-8979-e7d2028405c0
-- title:
--   Frame At: exists left inv
-- statement:
--   The Frame At construction uses the exists left inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameMinorValuation.lean#L117-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameMinorValuation.lean#L117-L150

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

theorem GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.exists_left_inv {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E : Type}
    [AddCommGroup E] [Module Ω E] {κ : Type} {x : κ → Ω} {L : Lat ξ E} {r n m : ℕ} {φ : Fin n → Module.Dual Ω E}
    (hg : IsTwistGen ξ x L m φ) {q : Cpt ξ} {c : κ} (hc : InChart ξ x c q) {b : Fin r → E}
    (hb : L.IsFrameAt b q) (a : Fin r) :
    ∃ g : Fin n → Ω, (∀ j, g j ∈ regAt ξ q) ∧ ∀ k, ∑ j, g j * (φ j (b k) / x c ^ m) = if a = k then 1 else 0 := by sorry
