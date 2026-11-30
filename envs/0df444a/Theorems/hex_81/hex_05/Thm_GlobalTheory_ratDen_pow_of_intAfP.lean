-- Prove2me | Theorems.hex_81.hex_05.Thm_GlobalTheory_ratDen_pow_of_intAfP
-- name    : GlobalTheory.ratDen_pow_of_intAfP
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:46:49.556496+00:00
-- url     : https://prove2.me/theorems/81057999-8267-579f-8931-1aacf665f88e
-- title:
--   Global Theory: rat Den pow of int Af P
-- statement:
--   The Global Theory construction uses the rat Den pow of int Af P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimePowMulEqIntOfIntegralFiniteAdeleAway.lean#L56-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimePowMulEqIntOfIntegralFiniteAdeleAway.lean#L56-L63

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_27.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimePowMulEqIntOfIntegralFiniteAdeleAway
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LKTrip GlobalTheory.LKMid
open scoped TensorProduct Classical
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open GlobalTheory

theorem GlobalTheory.ratDen_pow_of_intAfP : ∀ (p : ℕ) [Fact p.Prime] (q : ℚ), algebraMap ℚ (AfP p) q ∈ LevelExists.intAfP p →
    ∃ k : ℕ, ∃ a : ℤ, ((p ^ k : ℕ) : ℚ) * q = a := by sorry
