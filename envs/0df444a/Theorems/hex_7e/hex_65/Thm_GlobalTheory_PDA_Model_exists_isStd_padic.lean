-- Prove2me | Theorems.hex_7e.hex_65.Thm_GlobalTheory_PDA_Model_exists_isStd_padic
-- name    : GlobalTheory.PDA.Model.exists_isStd_padic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:56:03.387294+00:00
-- url     : https://prove2.me/theorems/7e6597f8-d986-5096-adf7-6767d2e05867
-- title:
--   Model: exists is Std padic
-- statement:
--   The Model construction uses the exists is Std padic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsStdOfInjective.lean#L135-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsStdOfInjective.lean#L135-L138

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_83.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsStdOfInjective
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
open DividedPowers TensorProduct
open GlobalTheory GlobalTheory.PDA GlobalTheory.PDA.Model
variable {B : Type} [CommRing B] {J : Ideal B}

theorem GlobalTheory.PDA.Model.exists_isStd_padic (p : ℕ) [Fact p.Prime] :
    ∃ η : DividedPowers ((stdPoly ℤ_[p]).ext (Ideal.span {(p : ℤ_[p])})),
      (stdPoly ℤ_[p]).IsStd (PadicInt.dividedPowers p) η := by sorry
