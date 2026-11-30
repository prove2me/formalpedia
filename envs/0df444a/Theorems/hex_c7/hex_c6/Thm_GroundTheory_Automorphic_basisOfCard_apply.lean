-- Prove2me | Theorems.hex_c7.hex_c6.Thm_GroundTheory_Automorphic_basisOfCard_apply
-- name    : GroundTheory.Automorphic.basisOfCard_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:47:24.892414+00:00
-- url     : https://prove2.me/theorems/c7c65eaa-5a29-5f00-ac07-17c69d922064
-- title:
--   Automorphic: basis Of Card apply
-- statement:
--   The Automorphic construction uses the basis Of Card apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/Reconstruction.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/Reconstruction.lean#L30-L33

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

theorem GroundTheory.Automorphic.basisOfCard_apply {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] {n : Type*} [Fintype n] {v : n → M} (hli : LinearIndependent k v)
    (hcard : Fintype.card n = finrank k M) (i : n) : basisOfCard hli hcard i = v i := by sorry
