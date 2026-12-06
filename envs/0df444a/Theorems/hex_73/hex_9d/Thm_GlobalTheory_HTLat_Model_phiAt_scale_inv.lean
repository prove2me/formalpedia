-- Prove2me | Theorems.hex_73.hex_9d.Thm_GlobalTheory_HTLat_Model_phiAt_scale_inv
-- name    : GlobalTheory.HTLat.Model.phiAt_scale_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:46:42.832381+00:00
-- url     : https://prove2.me/theorems/739dc51a-7a0e-5b3b-90e2-17126cf3c3d8
-- title:
--   Model: phi At scale inv
-- statement:
--   The Model construction uses the phi At scale inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsPointGaussian.lean#L48-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsPointGaussian.lean#L48-L61

import Mathlib
import Definitions.hex_77.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HodgeTateLatticePointFinrankTateModule
import Definitions.hex_ff.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPowPolAVPowPolOf
import Definitions.hex_50.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMatrixOrderActionOnPower
import Definitions.hex_c7.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsPointGaussian
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ChTor GlobalTheory.EigenSplit
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HTLat GlobalTheory.HTLat.Model
variable {O C : Type} [CommRing O] [Field C] [Algebra O C]
  {U : Type} [AddCommGroup U] [Module C U] [Module O U] [IsScalarTower O C U] {N : ℕ}
  (v : Valuation C ℝ≥0)
variable {U' : Type} [AddCommGroup U'] [Module C U'] [Module O U'] [IsScalarTower O C U']

theorem GlobalTheory.HTLat.Model.phiAt_scale_inv (p : ℕ) (h0 : v (p : C) ≠ 0) (h1 : v (p : C) < 1) (al : U →ₗ[C] U')
    (LW : Submodule O U) (Lom : Submodule O U') (f : Fin N → U) (j : ℕ) (lam : Fin N → ℝ)
    (hW : ∀ k : Fin N, (k : ℕ) < j → grNorm v LW f k ≠ 0) :
    phiAt_vp p v al (scaleLat (p : C)⁻¹ LW) Lom f j lam - phiAt_vp p v al LW Lom f j lam =
      -Real.log p * ∑ k : Fin N, if (k : ℕ) < j then lam k else 0 := by sorry
