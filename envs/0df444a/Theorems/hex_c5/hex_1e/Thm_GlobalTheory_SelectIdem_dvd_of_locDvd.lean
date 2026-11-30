-- Prove2me | Theorems.hex_c5.hex_1e.Thm_GlobalTheory_SelectIdem_dvd_of_locDvd
-- name    : GlobalTheory.SelectIdem.dvd_of_locDvd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:49:20.550515+00:00
-- url     : https://prove2.me/theorems/c51e21f0-bd23-54de-af7a-4b2cddbebe0a
-- title:
--   Select Idem: dvd of loc Dvd
-- statement:
--   The Select Idem construction uses the dvd of loc Dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCmIdempotentsSelectConjugatePrimes.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCmIdempotentsSelectConjugatePrimes.lean#L16-L26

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

theorem GlobalTheory.SelectIdem.dvd_of_locDvd {n x : R} (h : ∀ P : Ideal R, P.IsMaximal → LocDvd P n x) : n ∣ x := by sorry
