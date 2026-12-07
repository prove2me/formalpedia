-- Prove2me | Theorems.hex_8d.hex_6e.Thm_GlobalTheory_PureTensor_sum_prod_functionals
-- name    : GlobalTheory.PureTensor.sum_prod_functionals
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:53:05.355211+00:00
-- url     : https://prove2.me/theorems/8d6e2385-7e81-5f31-a176-7ff0ce8309ca
-- title:
--   Pure Tensor: sum prod functionals
-- statement:
--   The Pure Tensor construction uses the sum prod functionals property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumMultilinearVacuumOutside.lean#L12-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumMultilinearVacuumOutside.lean#L12-L48

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_8f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumMultilinearVacuumOutside
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PureTensor

theorem GlobalTheory.PureTensor.sum_prod_functionals {ι Y : Type} [DecidableEq ι] {X : ι → Type} (T : Finset ι) {m : ℕ}
    (f : Fin m → Y → ℂ) (φ : Fin m → ∀ v, X v → ℂ) (L : ∀ v, (X v → ℂ) →ₗ[ℂ] ℂ) (z₀ : ∀ v, X v)
    (h : ∀ y (z : ∀ v, X v), ∑ j, f j y * ∏ v ∈ T, φ j v (z v) = 0) (y : Y) :
    ∑ j, f j y * ∏ v ∈ T, L v (φ j v) = 0 := by sorry
