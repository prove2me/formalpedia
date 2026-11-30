-- Prove2me | Theorems.hex_6c.hex_0a.Thm_GlobalTheory_isInteger_of_maximalIdeal_pow_smul_isInteger
-- name    : GlobalTheory.isInteger_of_maximalIdeal_pow_smul_isInteger
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:28:39.396151+00:00
-- url     : https://prove2.me/theorems/6c0aeb97-d49e-4b4d-ae55-2c250616d4ee
-- title:
--   Global Theory: is Integer of maximal Ideal pow smul is Integer
-- statement:
--   The Global Theory construction uses the is Integer of maximal Ideal pow smul is Integer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegerOfMaximalIdealPowSmulIsInteger.lean#L72-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegerOfMaximalIdealPowSmulIsInteger.lean#L72-L90

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_e4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegerOfMaximalIdealPowSmulIsInteger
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

theorem GlobalTheory.isInteger_of_maximalIdeal_pow_smul_isInteger :
    ∀ (S : Type) [CommRing S] [IsRegularLocalRing S], 2 ≤ ringKrullDim S →
      ∀ (k : ℕ) (c : FractionRing S), (∀ a ∈ maximalIdeal S ^ k,
        IsLocalization.IsInteger S (a • c)) → IsLocalization.IsInteger S c := by sorry
