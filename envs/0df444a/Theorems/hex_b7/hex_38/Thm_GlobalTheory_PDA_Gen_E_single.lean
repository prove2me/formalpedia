-- Prove2me | Theorems.hex_b7.hex_38.Thm_GlobalTheory_PDA_Gen_E_single
-- name    : GlobalTheory.PDA.Gen.E_single
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T10:33:26.222449+00:00
-- url     : https://prove2.me/theorems/b738fbb2-17ff-46de-8131-6680b95fc72f
-- title:
--   Gen: E single
-- statement:
--   The Gen construction uses the E single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersOfGenerators.lean#L158-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersOfGenerators.lean#L158-L159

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
variable {ι : Type} (x : ι → B) (g : ι → ℕ → B)
variable {x g}

theorem GlobalTheory.PDA.Gen.E_single (h0 : ∀ i, g i 0 = 1) (i : ι) (a : B) : E g (Finsupp.single i a) = ser (g i) a := by sorry
