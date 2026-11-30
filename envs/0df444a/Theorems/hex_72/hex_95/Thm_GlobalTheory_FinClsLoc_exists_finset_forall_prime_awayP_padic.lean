-- Prove2me | Theorems.hex_72.hex_95.Thm_GlobalTheory_FinClsLoc_exists_finset_forall_prime_awayP_padic
-- name    : GlobalTheory.FinClsLoc.exists_finset_forall_prime_awayP_padic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:59:00.114041+00:00
-- url     : https://prove2.me/theorems/72954c98-6a18-58ec-8d63-6ea1990376c9
-- title:
--   Fin Cls Loc: exists finset forall prime away P padic
-- statement:
--   The Fin Cls Loc construction uses the exists finset forall prime away P padic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CofinitePlacesRealizePrimes.lean#L12-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CofinitePlacesRealizePrimes.lean#L12-L38

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_48.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordL
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntCZero
import Definitions.hex_d6.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CofinitePlacesRealizePrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.AwayOrb GlobalTheory.FinClsLoc
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.FinClsLoc
open IsDedekindDomain Rat.HeightOneSpectrum

theorem GlobalTheory.FinClsLoc.exists_finset_forall_prime_awayP_padic :
    ∀ (p : ℕ) [Fact p.Prime] (P : AwayP p → Prop), (∀ᶠ w in Filter.cofinite, P w) →
    ∃ S : Finset ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ∉ S → ∃ w : AwayP p, P w ∧ Nonempty (w.1.adicCompletion ℚ ≃+* ℚ_[ℓ]) := by sorry
