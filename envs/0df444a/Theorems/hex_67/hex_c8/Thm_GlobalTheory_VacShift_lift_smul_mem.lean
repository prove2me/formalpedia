-- Prove2me | Theorems.hex_67.hex_c8.Thm_GlobalTheory_VacShift_lift_smul_mem
-- name    : GlobalTheory.VacShift.lift_smul_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:27:00.711424+00:00
-- url     : https://prove2.me/theorems/67c84721-9e3a-587b-a312-b3ea08982e23
-- title:
--   Vac Shift: lift smul mem
-- statement:
--   The Vac Shift construction uses the lift smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalUnitLevi.lean#L111-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalUnitLevi.lean#L111-L138

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_09.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MemConfTOfDetNeZero
import Definitions.hex_3c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalUnitLevi
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open scoped GlobalTheory.VacAny
open GlobalTheory GlobalTheory.VacShift
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.VacShift.lift_smul_mem (hσ : ∀ x, σ (σ x) = x) {B : Base F E} {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d}
    {X₁ : Spc F E n₁} {W₁ : Spc F E d₁} {H : Plane E n n₁} {H' : Plane E d d₁} {i₀ i₁ j₀ j₁ r s : ℕ}
    (hW : W.IsSkew σ B r s) (hH : H.IsAdapted σ B X X₁ j₀ j₁) (hH' : H'.IsAdapted σ B W W₁ i₀ i₁) (v : Pl F)
    {z : Fv F v ⊗[F] E} (hz : z ∈ GlobalTheory.SnMass.locId v (idA σ H.𝔟 H'.𝔟)) :
    ((GlobalTheory.LatVac.liftV v).rTensor E z) • Matrix.vecMulVec (incV F H.x) (incV F H'.y) ∈ latAtV X W v := by sorry
