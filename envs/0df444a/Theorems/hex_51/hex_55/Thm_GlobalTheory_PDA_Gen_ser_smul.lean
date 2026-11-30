-- Prove2me | Theorems.hex_51.hex_55.Thm_GlobalTheory_PDA_Gen_ser_smul
-- name    : GlobalTheory.PDA.Gen.ser_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:12:34.303339+00:00
-- url     : https://prove2.me/theorems/51550d9a-68e8-5e4d-9406-58b8dee69695
-- title:
--   Gen: ser smul
-- statement:
--   The Gen construction uses the ser smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersOfGenerators.lean#L94-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersOfGenerators.lean#L94-L97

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

theorem GlobalTheory.PDA.Gen.ser_smul {g : ℕ → B} (a b : B) : ser g (a * b) = rescale a (ser g b) := by sorry
