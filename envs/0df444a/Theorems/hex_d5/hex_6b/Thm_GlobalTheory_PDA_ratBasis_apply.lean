-- Prove2me | Theorems.hex_d5.hex_6b.Thm_GlobalTheory_PDA_ratBasis_apply
-- name    : GlobalTheory.PDA.ratBasis_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:55:44.929211+00:00
-- url     : https://prove2.me/theorems/d56beac6-91c1-5e0a-a51c-0550391d95f9
-- title:
--   PDA: rat Basis apply
-- statement:
--   The PDA construction uses the rat Basis apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/RatBasisLinearIndependentInt.lean#L217-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/RatBasisLinearIndependentInt.lean#L217-L218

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
open Polynomial TensorProduct

theorem GlobalTheory.PDA.ratBasis_apply (n : ℕ) : ratBasis n = C ((n.factorial : ℚ)⁻¹) * X ^ n := by sorry
