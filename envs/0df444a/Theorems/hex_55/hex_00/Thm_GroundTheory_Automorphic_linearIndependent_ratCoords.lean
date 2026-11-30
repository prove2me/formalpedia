-- Prove2me | Theorems.hex_55.hex_00.Thm_GroundTheory_Automorphic_linearIndependent_ratCoords
-- name    : GroundTheory.Automorphic.linearIndependent_ratCoords
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:45:48.137146+00:00
-- url     : https://prove2.me/theorems/550029ad-082a-5a28-aaa4-64f559dd8b99
-- title:
--   Automorphic: linear Independent rat Coords
-- statement:
--   The Automorphic construction uses the linear Independent rat Coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/Reconstruction.lean#L41-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/Reconstruction.lean#L41-L53

import Mathlib
import Definitions.hex_25.hex_ff.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_IsIntegralVecCoordsOfRatCoordsSingle
import Definitions.hex_83.hex_75.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Reconstruction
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
variable {E : Type*} [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
variable {H : Matrix ι ι E}
omit [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E] [DecidableEq ι] [Fintype ι]
  [Fintype κ]

theorem GroundTheory.Automorphic.linearIndependent_ratCoords {E : Type*} [CommRing E] [Algebra K E] {N : ℕ}
    {b : Basis κ K E} {x : Fin N → ι → K ⊗[K] E}
    (hli : LinearIndependent ℝ fun i => ratEmb b (x i)) :
    LinearIndependent ℚ fun i => ratCoords b (x i) := by sorry
