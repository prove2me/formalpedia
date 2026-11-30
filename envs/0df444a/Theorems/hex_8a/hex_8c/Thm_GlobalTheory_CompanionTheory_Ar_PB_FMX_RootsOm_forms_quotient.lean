-- Prove2me | Theorems.hex_8a.hex_8c.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_RootsOm_forms_quotient
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FMX.RootsOm.forms_quotient
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:44:00.505596+00:00
-- url     : https://prove2.me/theorems/8a8ce2e0-46cf-5ec1-a864-509d948e8cc3
-- title:
--   Roots Om: forms quotient
-- statement:
--   The Roots Om construction uses the forms quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameTwistDegree.lean#L56-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameTwistDegree.lean#L56-L93

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_19.hex_48.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsLocalTwistTrivializationStatement
import Definitions.hex_44.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsReversedTriangularFrameChangeStatement
import Definitions.hex_42.hex_02.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsTriangularRegularFrameChangeStatement
import Definitions.hex_25.hex_47.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DetFacGMatEqOne
import Definitions.hex_ec.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptBasesLinearIndependentSpan
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Definitions.hex_58.hex_b7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsChartOfLineBundle
import Definitions.hex_c5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameTwistDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.RootsOm
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
set_option maxHeartbeats 4000000

theorem GlobalTheory.CompanionTheory.Ar.PB.FMX.RootsOm.forms_quotient {Ω Φ : Type} [Field Ω] [Field Φ] (i : Ω →+* Φ) (R₀ : Subring Ω) (R : Subring Φ)
    (hi : ∀ a ∈ R₀, i a ∈ R) {n r : ℕ} (A : Matrix (Fin n) (Fin r) Ω) (T : Matrix (Fin r) (Fin r) Ω)
    (C₀ : Matrix (Fin r) (Fin n) Ω) (t : Ω) (u U R₂ R₂' : Matrix (Fin r) (Fin r) Φ)
    (hreg : ∀ a b, (A * T) a b / t ∈ R₀) (hC₀ : ∀ a b, C₀ a b ∈ R₀)
    (hinv : ∀ a b, ∑ k, C₀ a k * ((A * T) k b / t) = if a = b then 1 else 0)
    (h2 : ∀ a b, R₂ a b ∈ R) (h2' : ∀ a b, R₂' a b ∈ R) (h1 : R₂ * R₂' = 1) (hu : u * U = T.map i * R₂) :
    ∃ C : Matrix (Fin r) (Fin n) Φ, (∀ a b, (A.map i * u * U) a b / i t ∈ R) ∧ (∀ a b, C a b ∈ R) ∧
      ∀ a b, ∑ k, C a k * ((A.map i * u * U) k b / i t) = if a = b then 1 else 0 := by sorry
