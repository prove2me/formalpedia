-- Prove2me | Theorems.hex_5d.hex_12.Thm_PositivityTheory_KB_PrincipalPrimes_exists_principal
-- name    : PositivityTheory.KB.PrincipalPrimes.exists_principal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:53:17.245776+00:00
-- url     : https://prove2.me/theorems/5d12cb82-af9f-59fb-82ce-fb1350cdef97
-- title:
--   Principal Primes: exists principal
-- statement:
--   The Principal Primes construction uses the exists principal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PrincipalPrimes/ExistsPrincipal.lean#L12-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PrincipalPrimes/ExistsPrincipal.lean#L12-L31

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

theorem PositivityTheory.KB.PrincipalPrimes.exists_principal (L : Type) [Field L] [NumberField L] (T : Set (HeightOneSpectrum (𝓞 L)))
    (hT : T.Finite) : ∃ v : HeightOneSpectrum (𝓞 L), v ∉ T ∧ v.asIdeal.IsPrincipal := by sorry
