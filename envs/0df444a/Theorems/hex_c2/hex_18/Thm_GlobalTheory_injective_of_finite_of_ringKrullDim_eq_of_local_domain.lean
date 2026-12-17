-- Prove2me | Theorems.hex_c2.hex_18.Thm_GlobalTheory_injective_of_finite_of_ringKrullDim_eq_of_local_domain
-- name    : GlobalTheory.injective_of_finite_of_ringKrullDim_eq_of_local_domain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:44:18.996747+00:00
-- url     : https://prove2.me/theorems/c218b34c-666e-5983-9ec9-6bed1b3a89c7
-- title:
--   Global Theory: injective of finite of ring Krull Dim eq of local domain
-- statement:
--   The Global Theory construction uses the injective of finite of ring Krull Dim eq of local domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveOfFiniteOfRingKrullDimEqLocalDomain.lean#L10-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveOfFiniteOfRingKrullDimEqLocalDomain.lean#L10-L26

import Mathlib
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUnifOfIsMumfordOf
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
import Definitions.hex_6a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfFiniteOfRingKrullDimEqLocalDomain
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
open IsLocalRing

theorem GlobalTheory.injective_of_finite_of_ringKrullDim_eq_of_local_domain :
    ∀ (B R : Type) [CommRing B] [IsDomain B] [IsLocalRing B] [IsNoetherianRing B] [CommRing R]
      [IsLocalRing R] (ψ : B →+* R), ψ.Finite → ringKrullDim R = ringKrullDim B →
      Function.Injective ψ := by sorry
