-- Prove2me | Theorems.hex_81.hex_97.Thm_GlobalTheory_MomOne_OKArith_exists_root_mod
-- name    : GlobalTheory.MomOne.OKArith.exists_root_mod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:45:54.99082+00:00
-- url     : https://prove2.me/theorems/819760f1-f833-4c81-8df1-d8bca018a799
-- title:
--   OKArith: exists root mod
-- statement:
--   The OKArith construction uses the exists root mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ImagQuadraticMaximalOrderArithmeticAtSplitPrime.lean#L74-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ImagQuadraticMaximalOrderArithmeticAtSplitPrime.lean#L74-L96

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.OKArith
variable {q : ℕ} [hq : Fact q.Prime]

theorem GlobalTheory.MomOne.OKArith.exists_root_mod {d k : ℕ} (hk : 4 * k = d + 1) (hs : Split d q) :
    ∃ a : ℤ, (q : ℤ) ∣ a ^ 2 - a + k := by sorry
