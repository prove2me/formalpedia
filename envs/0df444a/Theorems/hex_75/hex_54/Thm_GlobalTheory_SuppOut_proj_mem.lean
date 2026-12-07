-- Prove2me | Theorems.hex_75.hex_54.Thm_GlobalTheory_SuppOut_proj_mem
-- name    : GlobalTheory.SuppOut.proj_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:09:57.066478+00:00
-- url     : https://prove2.me/theorems/7554f1cc-3cf5-5e82-8ee3-cee15ed2c76a
-- title:
--   Supp Out: proj mem
-- statement:
--   The Supp Out construction uses the proj mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAIdeleUnitIntegralIdentity.lean#L109-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAIdeleUnitIntegralIdentity.lean#L109-L126

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_09.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MemConfTOfDetNeZero
import Definitions.hex_6f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergLatticeSelfDualEveryFinitePlace
import Definitions.hex_e2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddCharHalfTraceTensorLatticeHeisenbergCocycle
import Definitions.hex_8d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallySelfDualLatticeIndicatorIsVacuum
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_07.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneFormMemInverseDifferentStatement
import Definitions.hex_6c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAIdeleUnitIntegralIdentity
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
open GlobalTheory GlobalTheory.SuppOut
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem GlobalTheory.SuppOut.proj_mem [NumberField E] (σ : E →ₐ[F] E) (B : Base F E) {n d d₁ : ℕ} (X : Spc F E n) (W : Spc F E d)
    (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ : ℕ) (hH' : Plane.IsAdapted σ B H' W W₁ i₀ i₁) (v : Pl F)
    (γ : Matrix (Fin n) (Fin d) (AE F E)) (hγ : γ ∈ latAtV X W v) :
    γ * incM F (Matrix.vecMulVec (W.J *ᵥ fun i => σ (H'.y i)) H'.x) ∈ latAtV X W v := by sorry
