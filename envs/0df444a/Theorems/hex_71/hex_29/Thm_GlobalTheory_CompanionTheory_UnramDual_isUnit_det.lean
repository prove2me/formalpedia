-- Prove2me | Theorems.hex_71.hex_29.Thm_GlobalTheory_CompanionTheory_UnramDual_isUnit_det
-- name    : GlobalTheory.CompanionTheory.UnramDual.isUnit_det
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:18:11.673699+00:00
-- url     : https://prove2.me/theorems/71296783-39c3-4d29-bf93-05acaf519cc7
-- title:
--   Unram Dual: is Unit det
-- statement:
--   The Unram Dual construction uses the is Unit det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedDualFamilyHolds.lean#L46-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedDualFamilyHolds.lean#L46-L68

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_3f.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedDualFamilyHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnramDual
variable {A : Type*} [CommRing A] [IsLocalRing A] {ι : Type*} [Fintype ι]

theorem GlobalTheory.CompanionTheory.UnramDual.isUnit_det [DecidableEq ι] (e : ι → A ≃+* A)
    (hd : ∀ i j, i ≠ j → ∃ x, IsUnit (e i x - e j x)) (b : ι → A) (S : Set A)
    (hS : ∀ i, ∀ a ∈ S, e i a = a)
    (hspan : ∀ x, ∃ a : ι → A, (∀ i, a i ∈ S) ∧ x = ∑ i, a i * b i) :
    IsUnit (Matrix.of fun i j => e j (b i)).det := by sorry
