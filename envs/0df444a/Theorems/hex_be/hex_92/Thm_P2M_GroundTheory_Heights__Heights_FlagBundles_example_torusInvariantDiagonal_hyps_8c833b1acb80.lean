-- Prove2me | Theorems.hex_be.hex_92.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_example_torusInvariantDiagonal_hyps_8c833b1acb80
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_example_torusInvariantDiagonal_hyps_8c833b1acb80
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:22:57.793577+00:00
-- url     : https://prove2.me/theorems/be92cf6f-64cc-5047-9891-477e720ddfe9
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles example torus Invariant Diagonal hyps 8c833b1acb80: P2 M Ground Theory Heights  Heights Flag Bundles example torus Invariant Diagonal hyps 8c833b1acb80
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles example torus Invariant Diagonal hyps 8c833b1acb80 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles example torus Invariant Diagonal hyps 8c833b1acb80 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/Statements.lean#L374-L412
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/Statements.lean#L374-L412

import Mathlib
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate Matrix
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_example_torusInvariantDiagonal_hyps_8c833b1acb80 :
    DirectSum.IsInternal exampleLine ∧ (∀ i, Module.finrank ℂ (exampleLine i) = 1) ∧
    Function.Injective exampleChar ∧
    (∀ i, ∀ v ∈ exampleLine i, ∀ t : Circle, exampleRep t v = ((exampleChar i t : Circle) : ℂ) • v) ∧
    (∀ x y, exampleForm y x = conj (exampleForm x y)) ∧
    (∀ t x y, exampleForm (exampleRep t x) (exampleRep t y) = exampleForm x y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«example_torusInvariantDiagonal_hyps» := P2M_GroundTheory_Heights__Heights_FlagBundles_example_torusInvariantDiagonal_hyps_8c833b1acb80
