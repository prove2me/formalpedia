-- Prove2me | Theorems.hex_6d.hex_6a.Thm_GlobalTheory_CodimDual_different_exponent
-- name    : GlobalTheory.CodimDual.different_exponent
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:52:23.701037+00:00
-- url     : https://prove2.me/theorems/6d6a397c-f813-5cfb-9873-15c447207f36
-- title:
--   Codim Dual: different exponent
-- statement:
--   The Codim Dual construction uses the different exponent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceMemLocalizationIffForallPrime.lean#L45-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceMemLocalizationIffForallPrime.lean#L45-L63

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_91.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowDvdDifferentIdealIffPowSuccDvdMap
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_0a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceMemLocalizationIffForallPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option autoImplicit false
open GlobalTheory GlobalTheory.CodimDual
variable {A B : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CommRing B] [IsDedekindDomain B]
  [Algebra A B] [Module.Finite A B] [Module.IsTorsionFree A B] [CharZero (IsLocalRing.ResidueField A)]

theorem GlobalTheory.CodimDual.different_exponent (π : A) (hπ : IsLocalRing.maximalIdeal A = Ideal.span {π}) (Q : Ideal B) [hQ : Q.IsPrime]
    (s : B) (e : ℕ) (he : 1 ≤ e) (hsQ : s ∈ Q) (hs : ∀ y ∈ Q, ∃ c r : B, r ∉ Q ∧ r * y = c * s) (a r : B)
    (ha : a ∉ Q) (hr : r ∉ Q) (h : r * algebraMap A B π = a * s ^ e) :
    Q ^ (e - 1) ∣ differentIdeal A B ∧ ¬ Q ^ e ∣ differentIdeal A B := by sorry
