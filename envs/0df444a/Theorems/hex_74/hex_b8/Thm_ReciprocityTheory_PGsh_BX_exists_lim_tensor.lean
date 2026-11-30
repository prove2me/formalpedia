-- Prove2me | Theorems.hex_74.hex_b8.Thm_ReciprocityTheory_PGsh_BX_exists_lim_tensor
-- name    : ReciprocityTheory.PGsh.BX.exists_lim_tensor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T11:05:33.831122+00:00
-- url     : https://prove2.me/theorems/74b882dd-29be-5373-bc7e-47e71bbc8e75
-- title:
--   BX: exists lim tensor
-- statement:
--   The BX construction uses the exists lim tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/ExistsLimTensor.lean#L88-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/ExistsLimTensor.lean#L88-L100

import Definitions.hex_82.hex_d6.Def_ReciprocityTheory_DualLattices_NsmulKerZero
import Definitions.hex_03.hex_d4.Def_ReciprocityTheory_DualLattices_ExistsLimTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open ReciprocityTheory ReciprocityTheory.PGsh
universe u
variable {R₀ : Type u} [CommRing R₀]
open ReciprocityTheory.PGsh.BX
variable (B : BX R₀) {p : ℕ}

theorem ReciprocityTheory.PGsh.BX.exists_lim_tensor (Tw : ATowerL R₀ p) (wb : ∀ n, B.gg ⊗[R₀] (Tw.R n : Type u))
    (hwb : ∀ n, LinearMap.lTensor B.gg (Tw.r n).1.toLinearMap (wb (n + 1)) = wb n) :
    ∃ bt : B.gg ⊗[R₀] (Tw.O : Type u), ∀ n, LinearMap.lTensor B.gg (Tw.q n).1.toLinearMap bt = wb n := by sorry
