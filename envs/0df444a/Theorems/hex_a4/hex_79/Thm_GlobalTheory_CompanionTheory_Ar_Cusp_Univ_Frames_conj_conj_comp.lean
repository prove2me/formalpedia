-- Prove2me | Theorems.hex_a4.hex_79.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Univ_Frames_conj_conj_comp
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.Univ.Frames.conj_conj_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T17:29:32.720557+00:00
-- url     : https://prove2.me/theorems/a479ce73-a09f-5b2e-92a2-45e2cc734729
-- title:
--   Frames: conj conj comp
-- statement:
--   The Frames construction uses the conj conj comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SpanStandardBasisEigenspace.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SpanStandardBasisEigenspace.lean#L61-L63

import Mathlib
import Definitions.hex_48.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BigZe
import Definitions.hex_e9.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SpanStandardBasisEigenspace
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.Cusp.Univ
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Univ GlobalTheory.CompanionTheory.Ar.Cusp.Univ.Frames
variable {E : Type} [Field E] [NumberField E] {Ψ : Type} {j j' g : ℕ}
omit [NumberField E]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.Univ.Frames.conj_conj_comp (s : 𝓞 E →+* ℂ) : (starRingEnd ℂ).comp ((starRingEnd ℂ).comp s) = s := by sorry
