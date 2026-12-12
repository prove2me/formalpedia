-- Prove2me | Theorems.hex_d6.hex_d3.Thm_GlobalTheory_CompanionTheory_CapScal_split2
-- name    : GlobalTheory.CompanionTheory.CapScal.split2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:36:11.803315+00:00
-- url     : https://prove2.me/theorems/d6d3985f-8ef6-5b52-9439-2cfc4283abb6
-- title:
--   Cap Scal: split2
-- statement:
--   The Cap Scal construction uses the split2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarActionFifthReal.lean#L164-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarActionFifthReal.lean#L164-L237

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_75.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingHeckeCapelliOperators
import Definitions.hex_e9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarActionFifthReal
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CapScal
open Polynomial

theorem GlobalTheory.CompanionTheory.CapScal.split2 {A : Type} [CommRing A] [IsLocalRing A] {κ : Type} [DecidableEq κ] (ℓ : κ → A) (S : Finset κ) :
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → IsUnit (ℓ a - ℓ b)) → ∀ f g : A[X], f.Monic → g.Monic →
    f * g = ∏ a ∈ S, (X + C (ℓ a)) →
    ∃ S1 ⊆ S, f = ∏ a ∈ S1, (X + C (ℓ a)) ∧ g = ∏ a ∈ S \ S1, (X + C (ℓ a)) := by sorry
