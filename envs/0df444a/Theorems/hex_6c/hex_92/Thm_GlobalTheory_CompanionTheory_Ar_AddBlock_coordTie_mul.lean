-- Prove2me | Theorems.hex_6c.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_coordTie_mul
-- name    : GlobalTheory.CompanionTheory.Ar.AddBlock.coordTie_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:30:43.242142+00:00
-- url     : https://prove2.me/theorems/6c9252df-433a-4ec4-9491-fe8bb3527b00
-- title:
--   Add Block: coord Tie mul
-- statement:
--   The Add Block construction uses the coord Tie mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordsProductRefinement.lean#L309-L397
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordsProductRefinement.lean#L309-L397

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_0b.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsProductRefinement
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.AddBlock
open TopologicalSpace Opposite
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
variable {ξ}

theorem GlobalTheory.CompanionTheory.Ar.AddBlock.coordTie_mul {o : Type} [CommRing o] [Algebra o Ω] {κ κ' : Type} [Finite κ'] {x : κ → Ω}
    {s : κ' → Ω} (hx : CoordTie o ξ x) (hs : ∀ p : Cpt ξ, ∃ i, InChart ξ s i p) {T : Type}
    (z : T → Ω) (u : T → κ) (v : T → κ') (hz : ∀ q, z q = x (u q) * s (v q))
    (hsurj : ∀ c i, ∃ q, u q = c ∧ v q = i) : CoordTie o ξ z := by sorry
