-- Prove2me | Theorems.hex_cb.hex_e8.Thm_GlobalTheory_MomOne_OKArith_in_mul
-- name    : GlobalTheory.MomOne.OKArith.in_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:45:42.202684+00:00
-- url     : https://prove2.me/theorems/cbe8a07d-b7b9-5727-bd37-dbeeccbae8c7
-- title:
--   OKArith: in mul
-- statement:
--   The OKArith construction uses the in mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ImagQuadraticMaximalOrderArithmeticAtSplitPrime.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ImagQuadraticMaximalOrderArithmeticAtSplitPrime.lean#L41-L47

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

theorem GlobalTheory.MomOne.OKArith.in_mul {d k : ℕ} (hk : 4 * k = d + 1) {α β : ℂ} (ha : InOK d α) (hb : InOK d β) :
    InOK d (α * β) := by sorry
