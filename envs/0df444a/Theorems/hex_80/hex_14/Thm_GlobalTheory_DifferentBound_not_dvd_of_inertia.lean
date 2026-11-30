-- Prove2me | Theorems.hex_80.hex_14.Thm_GlobalTheory_DifferentBound_not_dvd_of_inertia
-- name    : GlobalTheory.DifferentBound.not_dvd_of_inertia
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T09:46:13.808181+00:00
-- url     : https://prove2.me/theorems/8014c03d-a590-47e0-b01d-9ca69c8149d2
-- title:
--   Different Bound: not dvd of inertia
-- statement:
--   The Different Bound construction uses the not dvd of inertia property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NatCastMulFinrankMemDifferentIdeal.lean#L20-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NatCastMulFinrankMemDifferentIdeal.lean#L20-L35

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NatCastMulFinrankMemDifferentIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FieldSize Pointwise
open scoped IntermediateField nonZeroDivisors
open GlobalTheory GlobalTheory.DifferentBound
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]

theorem GlobalTheory.DifferentBound.not_dvd_of_inertia (P : Ideal (𝓞 L)) [P.IsPrime] (hP : P ≠ ⊥)
    (h : ∀ σ : L ≃ₐ[K] L, (∀ x : 𝓞 L, σ • x - x ∈ P) → σ = 1) :
    ¬ P ∣ differentIdeal (𝓞 K) (𝓞 L) := by sorry
