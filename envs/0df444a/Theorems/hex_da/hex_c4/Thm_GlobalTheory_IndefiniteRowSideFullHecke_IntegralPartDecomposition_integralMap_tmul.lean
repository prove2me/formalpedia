-- Prove2me | Theorems.hex_da.hex_c4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IntegralPartDecomposition_integralMap_tmul
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition.integralMap_tmul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:37:36.127712+00:00
-- url     : https://prove2.me/theorems/dac47bd2-33a3-4ccd-8d16-f0b79f3c14a2
-- title:
--   Integral Part Decomposition: integral Map tmul
-- statement:
--   The Integral Part Decomposition construction uses the integral Map tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/IntegralPartDecomposition.lean#L98-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/IntegralPartDecomposition.lean#L98-L102

import Mathlib
import Definitions.hex_46.hex_cc.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_IntegralPartDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NumberField nonZeroDivisors Classical
open Module UniqueFactorizationMonoid IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition
variable {E : Type} [Field E] [NumberField E] {C : Type} [Field C] [CharZero C]
variable {ι : Type} [Fintype ι]

theorem GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition.integralMap_tmul (R : Subring C) (a : 𝓞 E) (x : R) :
    integralMap E R (a ⊗ₜ[ℤ] x) = (a : E) ⊗ₜ[ℚ] (x : C) := by sorry
