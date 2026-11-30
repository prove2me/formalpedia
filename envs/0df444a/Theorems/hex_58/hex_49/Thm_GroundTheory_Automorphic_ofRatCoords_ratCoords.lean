-- Prove2me | Theorems.hex_58.hex_49.Thm_GroundTheory_Automorphic_ofRatCoords_ratCoords
-- name    : GroundTheory.Automorphic.ofRatCoords_ratCoords
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:45:14.167065+00:00
-- url     : https://prove2.me/theorems/5849f299-e219-5b78-804d-2be96e0ad82d
-- title:
--   Automorphic: of Rat Coords rat Coords
-- statement:
--   The Automorphic construction uses the of Rat Coords rat Coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/IsIntegralVecCoordsOfRatCoordsSingle.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/IsIntegralVecCoordsOfRatCoordsSingle.lean#L34-L39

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

theorem GroundTheory.Automorphic.ofRatCoords_ratCoords (x : ι → K ⊗[K] E) : ofRatCoords b (ratCoords b x) = x := by sorry
