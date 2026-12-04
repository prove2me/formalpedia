-- Prove2me | Theorems.hex_ca.hex_55.Thm_GlobalTheory_PlaneCartan_blk_cartan
-- name    : GlobalTheory.PlaneCartan.blk_cartan
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:44:01.906325+00:00
-- url     : https://prove2.me/theorems/ca55db2c-e744-533e-9d02-09d5640bcb38
-- title:
--   Plane Cartan: blk cartan
-- statement:
--   The Plane Cartan construction uses the blk cartan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCartanInvolutionHyperbolicSwapExtension.lean#L87-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCartanInvolutionHyperbolicSwapExtension.lean#L87-L127

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0c.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLowLat
import Definitions.hex_1d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanInvolutionHyperbolicSwapExtension
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.PlaneSkew
open GlobalTheory GlobalTheory.PlaneCartan
open Matrix

theorem GlobalTheory.PlaneCartan.blk_cartan {m : ℕ} (G₁ θ₁ : Matrix (Fin m) (Fin m) ℂ) (h : IsCartan G₁ θ₁) :
    (Matrix.fromBlocks θ₁ 0 0 swapI) * (Matrix.fromBlocks θ₁ 0 0 swapI) = 1 ∧
    (Matrix.fromBlocks θ₁ 0 0 swapI)ᵀ * Matrix.fromBlocks G₁ 0 0 hypI * (Matrix.fromBlocks θ₁ 0 0 swapI).map star =
      Matrix.fromBlocks G₁ 0 0 hypI ∧
    ∀ y : Fin m ⊕ Fin 2 → ℂ, y ≠ 0 →
      0 < (((Matrix.fromBlocks θ₁ 0 0 swapI) *ᵥ y) ⬝ᵥ Matrix.fromBlocks G₁ 0 0 hypI *ᵥ star y).re := by sorry
