-- Prove2me | Theorems.hex_cb.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_exists_cover
-- name    : GlobalTheory.CompanionTheory.Ar.ChartTie.exists_cover
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:36:25.814227+00:00
-- url     : https://prove2.me/theorems/cba40a73-0149-4ef7-bc2d-2e0776b53a76
-- title:
--   Chart Tie: exists cover
-- statement:
--   The Chart Tie construction uses the exists cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsChartBundle.lean#L99-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsChartBundle.lean#L99-L131

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_2c.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsChartBundle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.ChartTie
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type} {x : κ → Ω}
  {c : κ} {E : Type} [AddCommGroup E] [Module Ω E]

theorem GlobalTheory.CompanionTheory.Ar.ChartTie.exists_cover (hT : CoordTie ℤ ξ x) (hc : x c ≠ 0) (Q : X.Opens → Prop)
    (hQ : ∀ p : Cpt ξ, InChart ξ x c p → ∃ V : X.Opens, p.1 ∈ V ∧ Q V) :
    ∃ (k : ℕ) (f g : Fin k → Ω), (∀ l, f l ∈ chartRing ℤ x c) ∧ (∀ l, g l ∈ chartRing ℤ x c) ∧
      ∑ l, g l * f l = 1 ∧
      ∀ l, ∃ V : X.Opens, Q V ∧ ∀ q : Cpt ξ, InChart ξ x c q → unitAt ξ q (f l) → q.1 ∈ V := by sorry
