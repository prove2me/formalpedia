-- Prove2me | Theorems.hex_7f.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_inChart_of_mul
-- name    : GlobalTheory.CompanionTheory.Ar.AddBlock.inChart_of_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:31:06.831082+00:00
-- url     : https://prove2.me/theorems/7f0c2baa-48f4-4b61-b3e3-79289b88c936
-- title:
--   Add Block: in Chart of mul
-- statement:
--   The Add Block construction uses the in Chart of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordsProductRefinement.lean#L292-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordsProductRefinement.lean#L292-L307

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

theorem GlobalTheory.CompanionTheory.Ar.AddBlock.inChart_of_mul {κ κ' : Type} {x : κ → Ω} {s : κ' → Ω} {c : κ} {i : κ'} {p : Cpt ξ}
    (hx : ∃ c, InChart ξ x c p) (hs : ∃ i, InChart ξ s i p) (hxc : x c ≠ 0) (hsi : s i ≠ 0)
    (h : ∀ c' i', x c' / x c * (s i' / s i) ∈ regAt ξ p) :
    InChart ξ x c p ∧ InChart ξ s i p := by sorry
