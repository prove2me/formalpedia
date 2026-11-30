-- Prove2me | Theorems.hex_b4.hex_d8.Thm_GlobalTheory_exists_prime_ne_maximalIdeal_of_one_le_ringKrullDim_quot
-- name    : GlobalTheory.exists_prime_ne_maximalIdeal_of_one_le_ringKrullDim_quot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:25:49.823562+00:00
-- url     : https://prove2.me/theorems/b4d8b39d-2d80-57db-b7dc-12a9b2bb527f
-- title:
--   Global Theory: exists prime ne maximal Ideal of one le ring Krull Dim quot
-- statement:
--   The Global Theory construction uses the exists prime ne maximal Ideal of one le ring Krull Dim quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CokernelTorsionOfFiniteLengthModElement.lean#L7-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CokernelTorsionOfFiniteLengthModElement.lean#L7-L24

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_9b.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CokernelTorsionOfFiniteLengthModElement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory

theorem GlobalTheory.exists_prime_ne_maximalIdeal_of_one_le_ringKrullDim_quot
    (R : Type) [CommRing R] [IsLocalRing R] (f : R)
    (hdim : 1 ≤ ringKrullDim (R ⧸ Ideal.span {f})) :
    ∃ P : Ideal R, P.IsPrime ∧ f ∈ P ∧ P ≠ maximalIdeal R := by sorry
