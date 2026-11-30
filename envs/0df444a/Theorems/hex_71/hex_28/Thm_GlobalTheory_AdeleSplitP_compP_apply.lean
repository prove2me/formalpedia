-- Prove2me | Theorems.hex_71.hex_28.Thm_GlobalTheory_AdeleSplitP_compP_apply
-- name    : GlobalTheory.AdeleSplitP.compP_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:15:34.416788+00:00
-- url     : https://prove2.me/theorems/7128d1c8-aac3-53aa-90e2-c9164d33a11e
-- title:
--   Adele Split P: comp P apply
-- statement:
--   The Adele Split P construction uses the comp P apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatFiniteAdelesSplitAwayFromPrimePadic.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatFiniteAdelesSplitAwayFromPrimePadic.lean#L39-L41

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_98.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatFiniteAdelesSplitAwayFromPrimePadic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.AdeleSplitP
open GlobalTheory.LKTrip Rat.HeightOneSpectrum
attribute [local instance] GlobalTheory.AdeleSplitP._p2m_local_instance_a1390c31c6_11

theorem GlobalTheory.AdeleSplitP.compP_apply (p : ℕ) [Fact p.Prime] (a : FiniteAdeleRing ℤ ℚ) :
    compP p a = ContinuousAlgEquiv.cast (R := ℚ) (A := fun q : Nat.Primes ↦ ℚ_[q]) (primesEquiv_placeP p)
      (adicCompletion.padicEquiv (placeP p) (a (placeP p))) := by sorry
