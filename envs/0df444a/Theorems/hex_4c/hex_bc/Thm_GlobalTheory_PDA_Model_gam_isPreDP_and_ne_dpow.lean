-- Prove2me | Theorems.hex_4c.hex_bc.Thm_GlobalTheory_PDA_Model_gam_isPreDP_and_ne_dpow
-- name    : GlobalTheory.PDA.Model.gam_isPreDP_and_ne_dpow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:55:59.840139+00:00
-- url     : https://prove2.me/theorems/4cbc943d-dea9-5296-9ef9-7fa2353d1289
-- title:
--   Model: gam is Pre DP and ne dpow
-- statement:
--   The Model construction uses the gam is Pre DP and ne dpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsStdOfInjective.lean#L151-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsStdOfInjective.lean#L151-L198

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

theorem GlobalTheory.PDA.Model.gam_isPreDP_and_ne_dpow : IsPreDP (Ideal.span {(2 : ZMod 4)}) gam ∧
    ∀ δ : DividedPowers (Ideal.span {(2 : ZMod 4)}), δ.dpow ≠ gam := by sorry
