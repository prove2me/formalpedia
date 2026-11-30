-- Prove2me | Theorems.hex_74.hex_4b.Thm_GroundTheory_Automorphic_ratCoords_sum
-- name    : GroundTheory.Automorphic.ratCoords_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:52:17.666524+00:00
-- url     : https://prove2.me/theorems/744bfbda-9e73-51d3-919f-fa4ffb56fd43
-- title:
--   Automorphic: rat Coords sum
-- statement:
--   The Automorphic construction uses the rat Coords sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/IsIntegralVecCoordsOfRatCoordsSingle.lean#L70-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/IsIntegralVecCoordsOfRatCoordsSingle.lean#L70-L75

import Mathlib
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Definitions.hex_e8.hex_0a.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_GramReduction
import Definitions.hex_25.hex_ff.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_IsIntegralVecCoordsOfRatCoordsSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct NumberField NumberField.InfinitePlace
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
omit [Algebra.IsQuadraticExtension K E] [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem GroundTheory.Automorphic.ratCoords_sum {ι' : Type*} {s : Finset ι'} (x : ι' → ι → K ⊗[K] E) :
    ratCoords b (∑ i ∈ s, x i) = ∑ i ∈ s, ratCoords b (x i) := by sorry
