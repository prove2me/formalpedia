-- Prove2me | Theorems.hex_d1.hex_4b.Thm_UpperTheory_admissible_prime_not_dvd_orderOf_and_not_dvd_level
-- name    : UpperTheory.admissible_prime_not_dvd_orderOf_and_not_dvd_level
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:31:07.514275+00:00
-- url     : https://prove2.me/theorems/d14be6aa-bfcb-483f-888e-4954324a2296
-- title:
--   Upper Theory: admissible prime not dvd order Of and not dvd level
-- statement:
--   The Upper Theory construction uses the admissible prime not dvd order Of and not dvd level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PrimitiveFrobeniusFixed/AdmissiblePrimeNotDvdOrderOfAndNotDvdLevel.lean#L6-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PrimitiveFrobeniusFixed/AdmissiblePrimeNotDvdOrderOfAndNotDvdLevel.lean#L6-L48

import Definitions.hex_46.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_IsAdmissiblePrimeListNil
import Definitions.hex_d1.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_AdmissiblePrimeNotDvdOrderOfAndNotDvdLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Odd UpperTheory.V.Stick UpperTheory.V.ML
open scoped nonZeroDivisors Pointwise

theorem UpperTheory.admissible_prime_not_dvd_orderOf_and_not_dvd_level :
    ∀ (l F r d : ℕ), F ≠ 0 → l.Prime → r.Prime → r ≡ 1 [MOD F] → ML.admitted l F r d → ¬ l ∣ orderOf (r : ZMod (F * d)) ∧ ¬ r ∣ F * d := by sorry
