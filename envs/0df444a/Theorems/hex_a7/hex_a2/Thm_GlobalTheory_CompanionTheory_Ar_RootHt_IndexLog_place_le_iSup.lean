-- Prove2me | Theorems.hex_a7.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_IndexLog_place_le_iSup
-- name    : GlobalTheory.CompanionTheory.Ar.RootHt.IndexLog.place_le_iSup
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:46:32.560662+00:00
-- url     : https://prove2.me/theorems/a7a2d20c-844b-5b9f-b68f-55aa17feb497
-- title:
--   Index Log: place le i Sup
-- statement:
--   The Index Log construction uses the place le i Sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LogCardQuotientBound.lean#L34-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LogCardQuotientBound.lean#L34-L53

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

theorem GlobalTheory.CompanionTheory.Ar.RootHt.IndexLog.place_le_iSup {M : Type} [AddCommGroup M] [Module (𝓞 L) M] (φ : M →ₗ[𝓞 L] L) {n : ℕ} (g : Fin n → M)
    (hg : Submodule.span (𝓞 L) (Set.range g) = ⊤) (v : FinitePlace L) (x : M) :
    v (φ x) ≤ ⨆ i, v (φ (g i)) := by sorry
