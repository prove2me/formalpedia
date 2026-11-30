-- Prove2me | Theorems.hex_6f.hex_44.Thm_P2M_CoverDenseAlt_Dense0_evalCone___24868d6a878f
-- name    : P2M_CoverDenseAlt_Dense0_evalCone___24868d6a878f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:00:05.839583+00:00
-- url     : https://prove2.me/theorems/6f4418fd-0e0f-540c-ae9f-bae4b6395fd5
-- title:
--   P2 M Cover Dense Alt Dense0 eval Cone   24868d6a878f: P2 M Cover Dense Alt Dense0 eval Cone   24868d6a878f
-- statement:
--   The P2 M Cover Dense Alt Dense0 eval Cone   24868d6a878f construction uses the P2 M Cover Dense Alt Dense0 eval Cone   24868d6a878f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/ExistsPointsBoundedLineHeights.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/ExistsPointsBoundedLineHeights.lean#L78-L81

import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_89.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveIsOrbit
import Definitions.hex_db.hex_2e.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_ExistsPointsBoundedLineHeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open CoverDenseAlt CoverDenseAlt.Dense0
open GroundTheory.Heights₂.Heights (Coord Cone blockIdx ArithVariety BlockNonzero coordField coordVec evalCone coordDeg)
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {n : K → ℕ}
  (e : ∀ k, ι k ≃ Fin (n k + 1))
omit [Fintype K] [DecidableEq K] [∀ k, Fintype (ι k)]

theorem P2M_CoverDenseAlt_Dense0_evalCone___24868d6a878f {F : Type} [CommRing F] (z : Cone n F) (f : MRing ι) :
    evalCone z (φ e f) = aeval (back e z) f := by sorry

alias «CoverDenseAlt».«Dense0».«evalCone_φ» := P2M_CoverDenseAlt_Dense0_evalCone___24868d6a878f
