-- Prove2me | Theorems.hex_6c.hex_46.Thm_CoverDenseAlt_Dense0_aeval_back_eq_zero_iff
-- name    : CoverDenseAlt.Dense0.aeval_back_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:56:55.821301+00:00
-- url     : https://prove2.me/theorems/6c46a59c-7338-5365-af66-b19854beb3fe
-- title:
--   Dense0: aeval back eq zero iff
-- statement:
--   The Dense0 construction uses the aeval back eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/ExistsPointsBoundedLineHeights.lean#L84-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/ExistsPointsBoundedLineHeights.lean#L84-L90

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

theorem CoverDenseAlt.Dense0.aeval_back_eq_zero_iff {L F : Type} [Field L] [Field F] (τ : L →+* F) (z : Cone n L) (f : MRing ι) :
    aeval (back e z) f = 0 ↔ evalCone (fun k i => τ (z k i)) (φ e f) = 0 := by sorry
