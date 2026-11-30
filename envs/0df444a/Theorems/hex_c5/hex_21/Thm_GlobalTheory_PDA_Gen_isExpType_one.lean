-- Prove2me | Theorems.hex_c5.hex_21.Thm_GlobalTheory_PDA_Gen_isExpType_one
-- name    : GlobalTheory.PDA.Gen.isExpType_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:12:30.011054+00:00
-- url     : https://prove2.me/theorems/c521ee8c-d383-5eac-9836-b89f99084394
-- title:
--   Gen: is Exp Type one
-- statement:
--   The Gen construction uses the is Exp Type one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersOfGenerators.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersOfGenerators.lean#L17-L23

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_d0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersOfGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA PowerSeries
open GlobalTheory GlobalTheory.PDA GlobalTheory.PDA.Gen
variable {B : Type} [CommRing B]

theorem GlobalTheory.PDA.Gen.isExpType_one : IsExpType (1 : PowerSeries B) := by sorry
