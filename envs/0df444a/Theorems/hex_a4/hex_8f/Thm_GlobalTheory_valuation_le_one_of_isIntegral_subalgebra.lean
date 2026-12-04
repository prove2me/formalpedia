-- Prove2me | Theorems.hex_a4.hex_8f.Thm_GlobalTheory_valuation_le_one_of_isIntegral_subalgebra
-- name    : GlobalTheory.valuation_le_one_of_isIntegral_subalgebra
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:00.539274+00:00
-- url     : https://prove2.me/theorems/a48fb54d-c2aa-557d-a72d-379ba665edcd
-- title:
--   Global Theory: valuation le one of is Integral subalgebra
-- statement:
--   The Global Theory construction uses the valuation le one of is Integral subalgebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLocalDomainValuationDominated.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLocalDomainValuationDominated.lean#L11-L18

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_94.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIntegralClosureOfEssFiniteTypeIntDomain
import Definitions.hex_e4.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteTypeValuationCenterStatement
import Definitions.hex_47.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalFiniteTypeOverStatement
import Definitions.hex_ab.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalDomainValuationCenterStatement
import Definitions.hex_bc.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalDomainValuationDominated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal TensorProduct
open GlobalTheory

theorem GlobalTheory.valuation_le_one_of_isIntegral_subalgebra : ∀ (A B k : Type) [CommRing A] [CommRing B] [Algebra A B] [Field k] (φ : B →+* k) (V : ValuationSubring k) (C : Subalgebra A B), (∀ c ∈ C, V.valuation (φ c) ≤ 1) → ∀ x : B, IsIntegral C x → V.valuation (φ x) ≤ 1 := by sorry
