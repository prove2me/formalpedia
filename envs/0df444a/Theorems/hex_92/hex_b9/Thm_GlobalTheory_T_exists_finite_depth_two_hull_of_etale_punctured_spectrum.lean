-- Prove2me | Theorems.hex_92.hex_b9.Thm_GlobalTheory_T_exists_finite_depth_two_hull_of_etale_punctured_spectrum
-- name    : GlobalTheory.T.exists_finite_depth_two_hull_of_etale_punctured_spectrum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:50:51.465063+00:00
-- url     : https://prove2.me/theorems/92b904ea-361b-43c6-92dd-ca4971a53f53
-- title:
--   T: exists finite depth two hull of etale punctured spectrum
-- statement:
--   The T construction uses the exists finite depth two hull of etale punctured spectrum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteDepthTwoHullOfEtalePuncturedSpectrumStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteDepthTwoHullOfEtalePuncturedSpectrumStatement.lean#L7-L8

import Mathlib
import Definitions.hex_39.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDepthTwoHullOfEtalePuncturedSpectrum
import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_1e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDepthTwoHullOfEtalePuncturedSpectrumStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_finite_depth_two_hull_of_etale_punctured_spectrum : ∀ (S : Type) [CommRing S] [IsRegularLocalRing S], 2 ≤ ringKrullDim S → ∀ (A : Type) [CommRing A] [Algebra S A] [Module.Finite S A], ReciprocityTheory.CA.ModDepthGE S A 1 → (∀ (p : Ideal S) [p.IsPrime], p ≠ maximalIdeal S → Algebra.Etale (Localization.AtPrime p) (TensorProduct S (Localization.AtPrime p) A)) → ∃ (A' : Type) (_ : CommRing A') (_ : Algebra S A'), Module.Finite S A' ∧ ∃ ι : A →ₐ[S] A', Function.Injective ι ∧ ReciprocityTheory.CA.ModDepthGE S A' 2 ∧ (∀ (p : Ideal S) [p.IsPrime], p ≠ maximalIdeal S → Algebra.Etale (Localization.AtPrime p) (TensorProduct S (Localization.AtPrime p) A')) ∧ ∃ k : ℕ, ∀ x ∈ maximalIdeal S ^ k, ∀ y : A', x • y ∈ ι.range := by sorry
