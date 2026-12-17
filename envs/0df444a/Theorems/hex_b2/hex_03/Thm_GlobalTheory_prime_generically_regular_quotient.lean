-- Prove2me | Theorems.hex_b2.hex_03.Thm_GlobalTheory_prime_generically_regular_quotient
-- name    : GlobalTheory.prime_generically_regular_quotient
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:48:07.598656+00:00
-- url     : https://prove2.me/theorems/b203790c-9c2a-5114-a172-924a29276e31
-- title:
--   Global Theory: prime generically regular quotient
-- statement:
--   The Global Theory construction uses the prime generically regular quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGenericallyRegularQuotientDominatingPrime.lean#L9-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGenericallyRegularQuotientDominatingPrime.lean#L9-L64

import Mathlib
import Definitions.hex_7f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularLocalRingQuotientOfDetDerivationUnitStatement
import Definitions.hex_88.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericJacobianDataOfPrimeStatement
import Definitions.hex_1a.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationQuotientComapEquiv
import Definitions.hex_c2.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericallyRegularQuotientDominatingPrime
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
open GlobalTheory

theorem GlobalTheory.prime_generically_regular_quotient :
    ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsRegularRing Λ] [PerfectField (FractionRing Λ)]
      (B : Type) [CommRing B] [Algebra Λ B] [Algebra.FiniteType Λ B] (p : Ideal B) [p.IsPrime],
      (∀ a : Λ, algebraMap Λ B a ∈ p → a = 0) → ∃ g, g ∉ p ∧ ∀ (q : Ideal B) [q.IsPrime], p ≤ q →
        g ∉ q → IsRegularLocalRing (Localization.AtPrime q ⧸
          p.map (algebraMap B (Localization.AtPrime q))) := by sorry
