-- Prove2me | Theorems.hex_62.hex_42.Thm_GlobalTheory_exists_finite_depth_two_hull_of_etale_off_closed_point
-- name    : GlobalTheory.exists_finite_depth_two_hull_of_etale_off_closed_point
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:48:21.927591+00:00
-- url     : https://prove2.me/theorems/62425dd5-8cd0-5756-a1d8-aad3d8ca046e
-- title:
--   Global Theory: exists finite depth two hull of etale off closed point
-- statement:
--   The Global Theory construction uses the exists finite depth two hull of etale off closed point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteDepthTwoHullOfEtalePuncturedSpectrum.lean#L16-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteDepthTwoHullOfEtalePuncturedSpectrum.lean#L16-L92

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_4e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModDepthGETwoOfIsIntegrallyClosedOfIsRegularLoca
import Definitions.hex_b1.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIdealTransformOfForallSmulMem
import Definitions.hex_70.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSMulRegularOfEtalePuncturedOfDepthPosDomainStatement
import Definitions.hex_7f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegerOfMaximalIdealPowSmulIsIntegerStatement
import Definitions.hex_cb.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FgOfSaturatedIdealPowerIntoImageStatement
import Definitions.hex_f4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalizationOfInjectiveCokernelKilledStatement
import Definitions.hex_da.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModDepthGETwoOfRegularQuotientNoSocleStatement
import Definitions.hex_29.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSmulMemOfForallExistsStatement
import Definitions.hex_39.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDepthTwoHullOfEtalePuncturedSpectrum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct Pointwise
open GlobalTheory

theorem GlobalTheory.exists_finite_depth_two_hull_of_etale_off_closed_point : ∀ (S : Type) [CommRing S] [IsRegularLocalRing S], 2 ≤ ringKrullDim S → ∀ (A : Type) [CommRing A] [Algebra S A] [Module.Finite S A], ReciprocityTheory.CA.ModDepthGE S A 1 → (∀ (p : Ideal S) [p.IsPrime], p ≠ maximalIdeal S → Algebra.Etale (Localization.AtPrime p) (TensorProduct S (Localization.AtPrime p) A)) → ∃ (A' : Type) (_ : CommRing A') (_ : Algebra S A'), Module.Finite S A' ∧ ∃ ι : A →ₐ[S] A', Function.Injective ι ∧ ReciprocityTheory.CA.ModDepthGE S A' 2 ∧ (∀ (p : Ideal S) [p.IsPrime], p ≠ maximalIdeal S → Algebra.Etale (Localization.AtPrime p) (TensorProduct S (Localization.AtPrime p) A')) ∧ ∃ k : ℕ, ∀ x ∈ maximalIdeal S ^ k, ∀ y : A', x • y ∈ ι.range := by sorry
