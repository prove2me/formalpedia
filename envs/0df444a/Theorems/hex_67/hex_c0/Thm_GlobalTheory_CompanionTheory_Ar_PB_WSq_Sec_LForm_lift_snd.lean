-- Prove2me | Theorems.hex_67.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_LForm_lift_snd
-- name    : GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.LForm.lift_snd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:17:59.496134+00:00
-- url     : https://prove2.me/theorems/67c07a44-63f8-56eb-8a71-3c4c72791f5c
-- title:
--   LForm: lift snd
-- statement:
--   The LForm construction uses the lift snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EqOfOrbitNormal.lean#L86-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EqOfOrbitNormal.lean#L86-L95

import Mathlib
import Definitions.hex_6b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsLocSec
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJMap
import Definitions.hex_3b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ElementaryTwistMinorOtherStepsStatement
import Definitions.hex_88.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistedAtlasCompatibilityStatement
import Definitions.hex_0a.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HoloOnDivCongr
import Definitions.hex_5b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsValueAtOfTorus
import Definitions.hex_63.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EqOfOrbitNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.LForm
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.LForm.lift_snd {k₀ : K} {L' L : (Σ o : Option K, ι (o.getD k₀)) → ℂ} {z : (Σ k, ι k) → ℂ}
    (hz : SameOrbit z (sndPt k₀ L)) (hL : SameOrbit L' L) :
    ∃ b : ℂ, b ≠ 0 ∧ ∀ m : ι k₀, L' ⟨none, m⟩ = b * z ⟨k₀, m⟩ := by sorry
