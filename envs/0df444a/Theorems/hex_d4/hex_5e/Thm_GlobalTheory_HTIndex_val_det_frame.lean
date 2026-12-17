-- Prove2me | Theorems.hex_d4.hex_5e.Thm_GlobalTheory_HTIndex_val_det_frame
-- name    : GlobalTheory.HTIndex.val_det_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:43:13.497782+00:00
-- url     : https://prove2.me/theorems/d45ef21b-1497-51d7-a644-db12b7837c74
-- title:
--   HTIndex: val det frame
-- statement:
--   The HTIndex construction uses the val det frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIndexRelOfHasSigFrames.lean#L200-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIndexRelOfHasSigFrames.lean#L200-L221

import Mathlib
import Definitions.hex_30.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisLatTQuotPure
import Definitions.hex_47.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSigFramesPatPoint
import Definitions.hex_c7.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsPointGaussian
import Definitions.hex_a4.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIndexRelOfHasSigFrames
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_1d.hex_13.Thm_GlobalTheory_CompHt_FormalChar_LimOf_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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
open NumberField GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.CompHt GlobalTheory.IndexIdeal
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.HTIndex
variable {O C : Type} [CommRing O] [Field C] [Algebra O C]
  {U : Type} [AddCommGroup U] [Module C U] [Module O U] [IsScalarTower O C U] {v : Valuation C ℝ≥0}

theorem GlobalTheory.HTIndex.val_det_frame (hv : v.Integers O) {U' : Type} [AddCommGroup U'] [Module C U'] [Module O U']
    [IsScalarTower O C U'] {n : ℕ} {La : Submodule O U} {F : Submodule C U} {La' : Submodule O U'} {F' : Submodule C U'}
    {f : Fin n → (U' →ₗ[C] U)} {d : O} (h : HasIndex C n (La ⊓ F.restrictScalars O)
      (⨆ a, (La' ⊓ F'.restrictScalars O).map ((f a).restrictScalars O)) (Ideal.span {d}))
    {x : Fin n → U} {g : Matrix (Fin n) (Fin n) C} (hg : g.det ≠ 0) (hx : Submodule.span C (Set.range x) = F)
    (hb : IsLatBasis C La fun i => ∑ j, g i j • x j) {y : Fin 1 → U'} {c : Matrix (Fin 1) (Fin 1) C} (hc : c.det ≠ 0)
    (hy : Submodule.span C (Set.range y) = F') (hb' : IsLatBasis C La' fun i => ∑ j, c i j • y j)
    {m : Matrix (Fin n) (Fin n) C} (hm : ∀ a, f a (y 0) = ∑ k, m a k • x k) :
    v c.det ^ n * v m.det = v g.det * v (algebraMap O C d) := by sorry
