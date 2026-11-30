-- Prove2me | Theorems.hex_d7.hex_95.Thm_GroundTheory_Automorphic_ratCoords_ofRatCoords
-- name    : GroundTheory.Automorphic.ratCoords_ofRatCoords
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:45:16.030848+00:00
-- url     : https://prove2.me/theorems/d795a93d-5182-5d85-a6bd-50e44a31b6c4
-- title:
--   Automorphic: rat Coords of Rat Coords
-- statement:
--   The Automorphic construction uses the rat Coords of Rat Coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/IsIntegralVecCoordsOfRatCoordsSingle.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/IsIntegralVecCoordsOfRatCoordsSingle.lean#L27-L31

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
omit [Algebra.IsQuadraticExtension K E] [Fintype ι] [DecidableEq ι]

theorem GroundTheory.Automorphic.ratCoords_ofRatCoords (c : (ι × κ) × IntBasisIdx K → ℚ) :
    ratCoords b (ofRatCoords b c) = c := by sorry
