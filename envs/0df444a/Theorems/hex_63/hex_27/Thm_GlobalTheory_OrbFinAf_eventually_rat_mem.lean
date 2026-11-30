-- Prove2me | Theorems.hex_63.hex_27.Thm_GlobalTheory_OrbFinAf_eventually_rat_mem
-- name    : GlobalTheory.OrbFinAf.eventually_rat_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:08:12.838042+00:00
-- url     : https://prove2.me/theorems/6327a46d-9f3c-5741-b1d2-583f34333690
-- title:
--   Orb Fin Af: eventually rat mem
-- statement:
--   The Orb Fin Af construction uses the eventually rat mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIntegralUnitaryPointsAtPlaceMulMem.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIntegralUnitaryPointsAtPlaceMulMem.lean#L31-L39

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_f8.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralUnitaryPointsAtPlaceMulMem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
open scoped RestrictedProduct
open GlobalTheory GlobalTheory.OrbFinAf

theorem GlobalTheory.OrbFinAf.eventually_rat_mem (p : ℕ) [Fact p.Prime] (q : ℚ) :
    ∀ᶠ v in (Filter.cofinite : Filter (AwayP p)),
      algebraMap ℚ (Qv v) q ∈ v.1.adicCompletionIntegers ℚ := by sorry
