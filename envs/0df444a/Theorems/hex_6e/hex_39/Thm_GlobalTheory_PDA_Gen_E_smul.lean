-- Prove2me | Theorems.hex_6e.hex_39.Thm_GlobalTheory_PDA_Gen_E_smul
-- name    : GlobalTheory.PDA.Gen.E_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:09:20.948741+00:00
-- url     : https://prove2.me/theorems/6e39b1d3-d5fb-589e-a5b5-4355cf7cedd0
-- title:
--   Gen: E smul
-- statement:
--   The Gen construction uses the E smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersOfGenerators.lean#L161-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersOfGenerators.lean#L161-L167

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

theorem GlobalTheory.PDA.Gen.E_smul (h0 : ∀ i, g i 0 = 1)
    (hm : ∀ i m n, g i m * g i n = ((m + n).choose m : B) * g i (m + n)) (a : B) (c : ι →₀ B) : E g (a • c) = rescale a (E g c) := by sorry
