-- Prove2me | Theorems.hex_d0.hex_7b.Thm_GlobalTheory_SelectIdem_LocDvd_of_not_mem
-- name    : GlobalTheory.SelectIdem.LocDvd.of_not_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:21:43.096785+00:00
-- url     : https://prove2.me/theorems/d07b8c6b-6be3-49e8-882a-8de8f6e0547e
-- title:
--   Loc Dvd: of not mem
-- statement:
--   The Loc Dvd construction uses the of not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCmIdempotentsSelectConjugatePrimes.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCmIdempotentsSelectConjugatePrimes.lean#L42-L43

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_8c.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCmIdempotentsSelectConjugatePrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
open GlobalTheory GlobalTheory.SelectIdem
variable {R : Type*} [CommRing R]

theorem GlobalTheory.SelectIdem.LocDvd.of_not_mem {P : Ideal R} {n : R} (h : n ∉ P) (x : R) : LocDvd P n x := by sorry
