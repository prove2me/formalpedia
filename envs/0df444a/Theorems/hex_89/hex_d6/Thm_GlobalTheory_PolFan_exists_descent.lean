-- Prove2me | Theorems.hex_89.hex_d6.Thm_GlobalTheory_PolFan_exists_descent
-- name    : GlobalTheory.PolFan.exists_descent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:58:51.063103+00:00
-- url     : https://prove2.me/theorems/89d6debf-34b2-58b9-add7-0f0352867030
-- title:
--   Pol Fan: exists descent
-- statement:
--   The Pol Fan construction uses the exists descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemStarDepthSetThroughRadicalFreePresentation.lean#L30-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemStarDepthSetThroughRadicalFreePresentation.lean#L30-L69

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_d7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemStarDepthSetThroughRadicalFreePresentation
import Theorems.hex_d8.hex_31.Thm_GlobalTheory_CompIdem_exists_descent
import Theorems.hex_8c.hex_62.Thm_GlobalTheory_DegKer_exists_descent
import Theorems.hex_00.hex_31.Thm_GlobalTheory_DescTheta_exists_descent
import Theorems.hex_e1.hex_19.Thm_GlobalTheory_HomDerivDescent_exists_descent
import Theorems.hex_0c.hex_f8.Thm_GlobalTheory_KeyGalDesc_exists_descent
import Theorems.hex_ba.hex_2d.Thm_GlobalTheory_LevelExpansion_exists_descent
import Theorems.hex_50.hex_fa.Thm_GlobalTheory_LinDescent_exists_descent
import Theorems.hex_2d.hex_5b.Thm_GlobalTheory_PointDescent_exists_descent
import Theorems.hex_6f.hex_d4.Thm_GlobalTheory_SpecialTorsion_exists_descent
import Theorems.hex_b4.hex_b2.Thm_GlobalTheory_UT_PullDescent_exists_descent
import Theorems.hex_36.hex_bb.Thm_GlobalTheory_UU_PackageDescent_exists_descent
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
open GlobalTheory GlobalTheory.PolFan

theorem GlobalTheory.PolFan.exists_descent {X X₁ M F' : Type} [AddCommGroup X] [AddCommGroup X₁] [AddCommGroup M] [iM : Module ℤ M]
    [FunLike F' X X₁] [AddMonoidHomClass F' X X₁] (q : F') (hq : Function.Surjective q) (F : X →ₗ[ℤ] X →ₗ[ℤ] M)
    (hL : ∀ x, q x = 0 → ∀ y, F x y = 0) (hR : ∀ x, q x = 0 → ∀ y, F y x = 0) :
    ∃ F₁ : X₁ →ₗ[ℤ] X₁ →ₗ[ℤ] M, ∀ a b, F₁ (q a) (q b) = F a b := by sorry
