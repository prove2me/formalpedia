-- Prove2me | Theorems.hex_68.hex_f6.Thm_GlobalTheory_MomOne_OKArith_exists_root
-- name    : GlobalTheory.MomOne.OKArith.exists_root
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:59:40.013064+00:00
-- url     : https://prove2.me/theorems/68f6d5ed-9dd8-5fea-b053-f8822a5e7c65
-- title:
--   OKArith: exists root
-- statement:
--   The OKArith construction uses the exists root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ImagQuadraticMaximalOrderArithmeticAtSplitPrime.lean#L105-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ImagQuadraticMaximalOrderArithmeticAtSplitPrime.lean#L105-L127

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

theorem GlobalTheory.MomOne.OKArith.exists_root {d k : ℕ} (hk : 4 * k = d + 1) (hs : Split d q) :
    ∃ z : ℤ_[q], z ^ 2 - z + k = 0 := by sorry
