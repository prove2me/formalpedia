-- Prove2me | Theorems.hex_99.hex_b6.Thm_UpperTheory_valuationRing_of_finite_dominating
-- name    : UpperTheory.valuationRing_of_finite_dominating
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:33:05.156462+00:00
-- url     : https://prove2.me/theorems/99b62b67-a8d3-4f4a-bd7b-41c50000d137
-- title:
--   Upper Theory: valuation Ring of finite dominating
-- statement:
--   The Upper Theory construction uses the valuation Ring of finite dominating property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ValuationRingOfFiniteDominating.lean#L28-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ValuationRingOfFiniteDominating.lean#L28-L80

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
import Definitions.hex_2e.hex_b7.Def_Development_AutomorphicArithmetic_DivisorFrames_ValuationRingOfFiniteDominating
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing NumberField IsDedekindDomain GlobalTheory.ValCount
open scoped Classical

theorem UpperTheory.valuationRing_of_finite_dominating :
    ∀ (R K A L : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K] [CommRing A] [IsDomain A] [IsLocalRing A] [IsIntegrallyClosed A] [Field L] [Algebra A L] [IsFractionRing A L] (φ : K →+* L), φ.Finite → ∀ ψ : R →+* A, (∀ r, algebraMap A L (ψ r) = φ (algebraMap R K r)) → ValuationRing A := by sorry
