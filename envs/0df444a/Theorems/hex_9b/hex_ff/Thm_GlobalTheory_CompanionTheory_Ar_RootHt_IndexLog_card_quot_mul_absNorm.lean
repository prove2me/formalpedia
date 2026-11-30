-- Prove2me | Theorems.hex_9b.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_IndexLog_card_quot_mul_absNorm
-- name    : GlobalTheory.CompanionTheory.Ar.RootHt.IndexLog.card_quot_mul_absNorm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:26:44.042655+00:00
-- url     : https://prove2.me/theorems/9bffa83d-a0e4-56f0-b8a0-49e999fcd85f
-- title:
--   Index Log: card quot mul abs Norm
-- statement:
--   The Index Log construction uses the card quot mul abs Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LogCardQuotientBound.lean#L17-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LogCardQuotientBound.lean#L17-L32

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_6f.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FieldChange
import Definitions.hex_23.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DenseHeight
import Definitions.hex_c3.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogCardQuotientBound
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
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.IndexLog
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.CompanionTheory.Ar.RootHt.IndexLog.card_quot_mul_absNorm {M : Type} [AddCommGroup M] [Module (𝓞 L) M] (ψ : M →ₗ[𝓞 L] 𝓞 L) (s : M) :
    Nat.card (M ⧸ Submodule.comap ψ (Ideal.span {ψ s} : Ideal (𝓞 L))) * Ideal.absNorm (LinearMap.range ψ) =
      Ideal.absNorm (Ideal.span {ψ s} : Ideal (𝓞 L)) := by sorry
