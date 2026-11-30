-- Prove2me | Theorems.hex_95.hex_a9.Thm_GroundTheory_Automorphic_isIntegral_vecCoords_ofRatCoords_single
-- name    : GroundTheory.Automorphic.isIntegral_vecCoords_ofRatCoords_single
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:50:48.537834+00:00
-- url     : https://prove2.me/theorems/95a9be89-fa4c-56ef-b579-3d3286b42ee2
-- title:
--   Automorphic: is Integral vec Coords of Rat Coords single
-- statement:
--   The Automorphic construction uses the is Integral vec Coords of Rat Coords single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/IsIntegralVecCoordsOfRatCoordsSingle.lean#L79-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/IsIntegralVecCoordsOfRatCoordsSingle.lean#L79-L89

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
omit [Algebra.IsQuadraticExtension K E] [Fintype ι]

theorem GroundTheory.Automorphic.isIntegral_vecCoords_ofRatCoords_single [DecidableEq κ] (j : (ι × κ) × IntBasisIdx K)
    (a : ι × κ) : IsIntegral ℤ (vecCoords K b (ofRatCoords b (Pi.single j 1)) a) := by sorry
