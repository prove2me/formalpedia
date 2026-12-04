-- Prove2me | Theorems.hex_8b.hex_e6.Thm_GlobalTheory_CompanionTheory_EllProp_orbit_preimage_eq
-- name    : GlobalTheory.CompanionTheory.EllProp.orbit_preimage_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:37:03.24448+00:00
-- url     : https://prove2.me/theorems/8be649d7-53c7-5497-a79e-2ca9786cab4f
-- title:
--   Ell Prop: orbit preimage eq
-- statement:
--   The Ell Prop construction uses the orbit preimage eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrbitPreimageEq.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrbitPreimageEq.lean#L15-L23

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_a4.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrbitPreimageEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open PositivityTheory.Rg.BcB.G8
open PositivityTheory.Rg.Tf.Loc (twConj)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EllProp

theorem GlobalTheory.CompanionTheory.EllProp.orbit_preimage_eq {G : Type*} [Group G] (θ : Monoid.End G) (g d : G) (C : Set G) :
    {x | twConj θ x (twConj θ g d) ∈ C} = (fun y => g⁻¹ * y) '' {y | twConj θ y d ∈ C} := by sorry
