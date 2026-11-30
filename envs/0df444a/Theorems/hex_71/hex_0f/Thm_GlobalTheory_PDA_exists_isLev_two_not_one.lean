-- Prove2me | Theorems.hex_71.hex_0f.Thm_GlobalTheory_PDA_exists_isLev_two_not_one
-- name    : GlobalTheory.PDA.exists_isLev_two_not_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:59:55.242188+00:00
-- url     : https://prove2.me/theorems/710f0b01-544b-4351-8fe6-d0fdb2bc7eb4
-- title:
--   PDA: exists is Lev two not one
-- statement:
--   The PDA construction uses the exists is Lev two not one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/RatBasisLinearIndependentInt.lean#L147-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/RatBasisLinearIndependentInt.lean#L147-L152

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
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
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B] {J : Ideal B}
attribute [instance] PDPoly.ring PDPoly.alg

theorem GlobalTheory.PDA.exists_isLev_two_not_one :
    ∃ δ : DividedPowers (Ideal.span {(2 : ZMod 4)}), IsLev δ 2 ∧ ¬ IsLev δ 1 := by sorry
