-- Prove2me | Theorems.hex_d8.hex_fd.Thm_GlobalTheory_SelectIdem_LocDvd_of_dvd
-- name    : GlobalTheory.SelectIdem.LocDvd.of_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T10:29:32.315405+00:00
-- url     : https://prove2.me/theorems/d8fd5669-b4b6-47c2-a0bc-47043365cab7
-- title:
--   Loc Dvd: of dvd
-- statement:
--   The Loc Dvd construction uses the of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCmIdempotentsSelectConjugatePrimes.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCmIdempotentsSelectConjugatePrimes.lean#L37-L40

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

theorem GlobalTheory.SelectIdem.LocDvd.of_dvd {P : Ideal R} {n m x : R} (h : n ∣ m) (hx : LocDvd P m x) :
    LocDvd P n x := by sorry
