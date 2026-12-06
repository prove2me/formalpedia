-- Prove2me | Theorems.hex_ca.hex_86.Thm_GlobalTheory_MixedLagrXW_replicateCol_transpose_mul_J_mul_map_eq_zero_of_isAdapted
-- name    : GlobalTheory.MixedLagrXW.replicateCol_transpose_mul_J_mul_map_eq_zero_of_isAdapted
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:02:17.448842+00:00
-- url     : https://prove2.me/theorems/ca863bcc-4e41-55f6-a6ad-4417a8ff07d0
-- title:
--   Mixed Lagr XW: replicate Col transpose mul J mul map eq zero of is Adapted
-- statement:
--   The Mixed Lagr XW construction uses the replicate Col transpose mul J mul map eq zero of is Adapted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairAdaptedPlanes.lean#L74-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairAdaptedPlanes.lean#L74-L78

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_db.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairDescendsAlongAdaptedPlane
import Definitions.hex_ca.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairAdaptedPlanes
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.MixedLagrXW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
  {H : Plane E n n₁} {H' : Plane E d d₁} {j₀ j₁ i₀ i₁ : ℕ}
open GlobalTheory.MixedLagrX

theorem GlobalTheory.MixedLagrXW.replicateCol_transpose_mul_J_mul_map_eq_zero_of_isAdapted {k k₁ : ℕ} {Y : Spc F E k} {Y₁ : Spc F E k₁} {G : Plane E k k₁} {a b : ℕ} (hG : G.IsAdapted σ B Y Y₁ a b) :
    (Matrix.replicateCol Unit G.x)ᵀ * Y.J * (Matrix.replicateCol Unit G.x).map σ = 0 := by sorry
