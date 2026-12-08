-- Prove2me | Theorems.hex_86.hex_61.Thm_GlobalTheory_ContinuousRepresentationCoefficients_continuous_coeff_of_separating
-- name    : GlobalTheory.ContinuousRepresentationCoefficients.continuous_coeff_of_separating
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T02:08:35.043231+00:00
-- url     : https://prove2.me/theorems/8661f42b-f8e1-5dfb-a2a6-ae85677c1b48
-- title:
--   Continuous Representation Coefficients: continuous coeff of separating
-- statement:
--   The Continuous Representation Coefficients construction uses the continuous coeff of separating property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousCoeffOfSeparating.lean#L6-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousCoeffOfSeparating.lean#L6-L20

import Mathlib
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCoeffOfSeparating
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ContinuousRepresentationCoefficients

theorem GlobalTheory.ContinuousRepresentationCoefficients.continuous_coeff_of_separating {X V ι : Type} [TopologicalSpace X] [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (L : ι → V →ₗ[ℂ] ℂ)
    (hL : ∀ v, (∀ i, L i v = 0) → v = 0) (f : X → V) (hf : ∀ i, Continuous fun x => L i (f x))
    (ℓ : Module.Dual ℂ V) : Continuous fun x => ℓ (f x) := by sorry
