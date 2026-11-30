-- Prove2me | Theorems.hex_83.hex_7a.Thm_GlobalTheory_SqrtUnram_sqrt_neg_prime_mem_Kur
-- name    : GlobalTheory.SqrtUnram.sqrt_neg_prime_mem_Kur
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:08:14.936892+00:00
-- url     : https://prove2.me/theorems/837a5aab-a8db-59d6-82fd-60cf17a398b2
-- title:
--   Sqrt Unram: sqrt neg prime mem Kur
-- statement:
--   The Sqrt Unram construction uses the sqrt neg prime mem Kur property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SqrtNegPrimeMemKur.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SqrtNegPrimeMemKur.lean#L12-L17

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_5d.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemKsOfKur
import Definitions.hex_5e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SqrtNegPrimeMemKur
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.N
open scoped Pointwise
open GlobalTheory GlobalTheory.SqrtUnram

theorem GlobalTheory.SqrtUnram.sqrt_neg_prime_mem_Kur : ∀ (l : ℕ) [Fact l.Prime] (q : ℕ), q.Prime → q % 4 = 3 → l ≠ q →
    ∀ x : PadicAlgCl l, x ^ 2 = -(q : PadicAlgCl l) → x ∈ Loc.MaximalUnramifiedExtension l := by sorry
