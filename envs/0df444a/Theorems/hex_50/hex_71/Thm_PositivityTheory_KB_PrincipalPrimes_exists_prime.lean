-- Prove2me | Theorems.hex_50.hex_71.Thm_PositivityTheory_KB_PrincipalPrimes_exists_prime
-- name    : PositivityTheory.KB.PrincipalPrimes.exists_prime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:53:08.344807+00:00
-- url     : https://prove2.me/theorems/50716788-6bc1-51b9-8cab-9f2414b527f8
-- title:
--   Principal Primes: exists prime
-- statement:
--   The Principal Primes construction uses the exists prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PrincipalPrimes/ExistsPrincipal.lean#L38-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PrincipalPrimes/ExistsPrincipal.lean#L38-L48

import Mathlib
import Definitions.hex_6e.hex_e6.Def_GroundTheory_GlobalFields_ClassFieldConsequences_HilbertClassField
import Definitions.hex_78.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_Chebotarev
import Definitions.hex_59.hex_bc.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_ExistsPrimeAbsNormOfHasDirichletDensity
import Definitions.hex_e6.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PrincipalPrimes_ExistsPrincipal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.PrincipalPrimes

theorem PositivityTheory.KB.PrincipalPrimes.exists_prime (L : Type) [Field L] [NumberField L] (B : ℕ) :
    ∃ π : 𝓞 L, Prime π ∧ B ≤ Ideal.absNorm (Ideal.span {π}) := by sorry
