-- Prove2me | Theorems.hex_5b.hex_4c.Thm_GlobalTheory_Poinc_exists_nat_mul_eq_sum_of_injective
-- name    : GlobalTheory.Poinc.exists_nat_mul_eq_sum_of_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T17:39:16.627374+00:00
-- url     : https://prove2.me/theorems/5b4c3362-5e07-5982-8334-92e40456171f
-- title:
--   Poinc: exists nat mul eq sum of injective
-- statement:
--   The Poinc construction uses the exists nat mul eq sum of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinFormBilinFormsEqSumMinimiserValues.lean#L75-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinFormBilinFormsEqSumMinimiserValues.lean#L75-L95

import Mathlib
import Definitions.hex_8e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmBilinFormEqZeroOfWeightedQuadraticSumLiftsStatement
import Definitions.hex_70.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinFormBilinFormsEqSumMinimiserValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
open Matrix
open GlobalTheory GlobalTheory.Poinc

theorem GlobalTheory.Poinc.exists_nat_mul_eq_sum_of_injective {M ι : Type} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    [Fintype ι] [DecidableEq ι] (g : M →ₗ[ℤ] (ι → ℤ)) (hg : Function.Injective g) (w : M →ₗ[ℤ] ℤ) :
    ∃ D : ℕ, 0 < D ∧ ∃ ν : ι → ℤ, ∀ x, (D : ℤ) * w x = ∑ c, ν c * g x c := by sorry
