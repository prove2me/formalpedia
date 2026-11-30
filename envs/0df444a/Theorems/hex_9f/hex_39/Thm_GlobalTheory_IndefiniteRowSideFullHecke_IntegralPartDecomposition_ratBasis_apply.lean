-- Prove2me | Theorems.hex_9f.hex_39.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IntegralPartDecomposition_ratBasis_apply
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition.ratBasis_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:23:56.048558+00:00
-- url     : https://prove2.me/theorems/9f39225e-35a9-5443-9b6e-ee01aaeb680b
-- title:
--   Integral Part Decomposition: rat Basis apply
-- statement:
--   The Integral Part Decomposition construction uses the rat Basis apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/IntegralPartDecomposition.lean#L95-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/IntegralPartDecomposition.lean#L95-L96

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
omit [Fintype ι]

theorem GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition.ratBasis_apply (b : Basis ι ℤ (𝓞 E)) (i : ι) : ratBasis b i = ((b i : 𝓞 E) : E) := by sorry
