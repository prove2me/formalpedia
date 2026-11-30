-- Prove2me | Theorems.hex_7f.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_FlagFib_FibOrth_orth_sat
-- name    : GlobalTheory.CompanionTheory.Ar.FlagFib.FibOrth.orth_sat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:23:01.078935+00:00
-- url     : https://prove2.me/theorems/7f8ae2f9-69d9-5b7b-a039-19100e7d9c3b
-- title:
--   Fib Orth: orth sat
-- statement:
--   The Fib Orth construction uses the orth sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/OrthogonalMetricHermitianBundle.lean#L55-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/OrthogonalMetricHermitianBundle.lean#L55-L77

import Mathlib
import Definitions.hex_65.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSubFibreSubFib
import Definitions.hex_ae.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitNatCastStalk
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_70.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsConstStalk
import Definitions.hex_26.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FinrankFiniteFlatTorsionSubschemeEqCardPoints
import Definitions.hex_93.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtEigen
import Definitions.hex_39.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OrthogonalMetricHermitianBundle
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagFib GlobalTheory.CompanionTheory.Ar.FlagFib.FibOrth
open GroundTheory.Heights₂.Heights LieTangent
variable {L : Type} [Field L]
variable [NumberField L]

theorem GlobalTheory.CompanionTheory.Ar.FlagFib.FibOrth.orth_sat (B : HermitianBundle.{0} L) (σ : L →+* ℂ) (A A' : Set B.carrier)
    (h : ∀ x ∈ A, ∀ x' ∈ A',
      (B.metric.form σ).inner ((1 : ComplexAt σ) ⊗ₜ[𝓞 L] x) ((1 : ComplexAt σ) ⊗ₜ[𝓞 L] x') = 0)
    (x x' : B.carrier) (a a' : 𝓞 L) (ha : a ≠ 0) (ha' : a' ≠ 0) (hx : a • x ∈ Submodule.span (𝓞 L) A)
    (hx' : a' • x' ∈ Submodule.span (𝓞 L) A') :
    (B.metric.form σ).inner ((1 : ComplexAt σ) ⊗ₜ[𝓞 L] x) ((1 : ComplexAt σ) ⊗ₜ[𝓞 L] x') = 0 := by sorry
