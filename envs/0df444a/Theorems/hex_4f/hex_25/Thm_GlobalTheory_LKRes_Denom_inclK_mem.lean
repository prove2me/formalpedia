-- Prove2me | Theorems.hex_4f.hex_25.Thm_GlobalTheory_LKRes_Denom_inclK_mem
-- name    : GlobalTheory.LKRes.Denom.inclK_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:01:20.831273+00:00
-- url     : https://prove2.me/theorems/4f2520b4-caed-5da3-9a5c-1e23d5181704
-- title:
--   Denom: incl K mem
-- statement:
--   The Denom construction uses the incl K mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPadicPowMulMemTensorUnramifiedIntegers.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPadicPowMulMemTensorUnramifiedIntegers.lean#L23-L24

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_4b.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapInclKMemTwCentResOne
import Definitions.hex_8e.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMulNormLeOne
import Definitions.hex_a8.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPadicPowMulMemTensorUnramifiedIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKRes GlobalTheory.LKRes.Denom
variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (r : ℕ)

theorem GlobalTheory.LKRes.Denom.inclK_mem (a : K) (ha : ‖(a : PadicAlgCl p)‖ ≤ 1) : inclK p K r a ∈ intKQ p K r := by sorry
