-- Prove2me | Theorems.hex_a4.hex_8d.Thm_GlobalTheory_PDA_isLev_top_of_subsingleton
-- name    : GlobalTheory.PDA.isLev_top_of_subsingleton
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:55:48.824829+00:00
-- url     : https://prove2.me/theorems/a48d24b3-10e7-5baf-8c2a-3911bae4f172
-- title:
--   PDA: is Lev top of subsingleton
-- statement:
--   The PDA construction uses the is Lev top of subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/RatBasisLinearIndependentInt.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/RatBasisLinearIndependentInt.lean#L54-L55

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

theorem GlobalTheory.PDA.isLev_top_of_subsingleton [Subsingleton B] (δ : DividedPowers J) (N : ℕ) : IsLev δ N := by sorry
