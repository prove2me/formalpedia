-- Prove2me | Theorems.hex_71.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_LForm_holoOn_step
-- name    : GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.LForm.holoOn_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:18:09.555158+00:00
-- url     : https://prove2.me/theorems/7162716a-5f27-503c-afbd-475cda5b1228
-- title:
--   LForm: holo On step
-- statement:
--   The LForm construction uses the holo On step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EqOfOrbitNormal.lean#L114-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EqOfOrbitNormal.lean#L114-L118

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

theorem GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.LForm.holoOn_step {N e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X} {V : Set X} (hV : IsOpen V)
    {S : Finset (Fin N)} {f : X → ℂ} {v : Finset (Fin N) → X → ℂ} {h : X → Matrix (Fin N) (Fin N) ℂ}
    (hv : ∀ I, A.HoloOn V (v I)) (hh : ∀ a b, A.HoloOn V fun y => h y a b)
    (hf : ∀ w ∈ V, f w = ∑ I, v I w * minorIJ (h w) I S) : A.HoloOn V f := by sorry
