-- Prove2me | Theorems.hex_64.hex_f9.Thm_GlobalTheory_CompanionTheory_HopfFrob_exists_algHom_ne_zero_of_not_isNilpotent
-- name    : GlobalTheory.CompanionTheory.HopfFrob.exists_algHom_ne_zero_of_not_isNilpotent
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:20:36.138322+00:00
-- url     : https://prove2.me/theorems/64f904cb-17d1-461a-8c3d-f72e5044bc9e
-- title:
--   Hopf Frob: exists alg Hom ne zero of not is Nilpotent
-- statement:
--   The Hopf Frob construction uses the exists alg Hom ne zero of not is Nilpotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FrobeniusStableSubspaceElement.lean#L6-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FrobeniusStableSubspaceElement.lean#L6-L26

import Mathlib
import Definitions.hex_b4.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrobeniusStableSubspaceElement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfFrob

theorem GlobalTheory.CompanionTheory.HopfFrob.exists_algHom_ne_zero_of_not_isNilpotent
    {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [Algebra k A]
    [Module.Finite k A] {f : A} (hf : ¬ IsNilpotent f) :
    ∃ x : A →ₐ[k] k, x f ≠ 0 := by sorry
