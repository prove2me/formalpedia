-- Prove2me | Theorems.hex_98.hex_c2.Thm_ReciprocityTheory_PGsh_BX_nsmul_ker_zero
-- name    : ReciprocityTheory.PGsh.BX.nsmul_ker_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T11:06:13.45154+00:00
-- url     : https://prove2.me/theorems/98c2b5da-ddc1-57a9-a6c3-2d39f149ac2f
-- title:
--   BX: nsmul ker zero
-- statement:
--   The BX construction uses the nsmul ker zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/NsmulKerZero.lean#L52-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/NsmulKerZero.lean#L52-L62

import Definitions.hex_33.hex_b1.Def_ReciprocityTheory_DualLattices_IsHeightUnique
import Definitions.hex_82.hex_d6.Def_ReciprocityTheory_DualLattices_NsmulKerZero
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

theorem ReciprocityTheory.PGsh.BX.nsmul_ker_zero (Tw : ATower R₀ p) (n : ℕ) (V : B.gg ⊗[R₀] (Tw.π n).ker) :
    (p ^ (n + 1)) • V = 0 := by sorry
