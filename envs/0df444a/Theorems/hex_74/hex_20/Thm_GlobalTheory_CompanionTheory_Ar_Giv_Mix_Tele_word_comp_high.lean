-- Prove2me | Theorems.hex_74.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Mix_Tele_word_comp_high
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.Mix.Tele.word_comp_high
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:00:39.197631+00:00
-- url     : https://prove2.me/theorems/742085a3-ec4d-5f85-b9b0-14dba0d61cef
-- title:
--   Tele: word comp high
-- statement:
--   The Tele construction uses the word comp high property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IntersectionNumberTelescoping.lean#L44-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IntersectionNumberTelescoping.lean#L44-L58

import Mathlib
import Definitions.hex_66.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesLimitTTop
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_99.hex_87.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogRatio
import Definitions.hex_73.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PTelescope
import Definitions.hex_06.hex_35.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MetricLocal
import Definitions.hex_86.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionNumberTelescoping
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.Giv.Mix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.Mix GlobalTheory.CompanionTheory.Ar.Giv.Mix.Tele
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.Giv.Mix.Tele.word_comp_high {n : ℕ} (a a₀ A' : HermLine ι) (k m : ℕ) (hm : m < n + 1) :
    word (n := n) a a₀ A' k (m + 1) ∘ positionPerm ⟨m, hm⟩ = Fin.snoc (mixWord (n := n) a a₀ A' k m) a := by sorry
