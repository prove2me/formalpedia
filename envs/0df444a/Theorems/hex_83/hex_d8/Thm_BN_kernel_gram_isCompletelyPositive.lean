-- Prove2me | Theorems.hex_83.hex_d8.Thm_BN_kernel_gram_isCompletelyPositive
-- name    : BN.kernel_gram_isCompletelyPositive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:35:33.280479+00:00
-- url     : https://prove2.me/theorems/83d839dc-b226-5446-ac7a-45b638e2412e
-- title:
--   BN: kernel gram is Completely Positive
-- statement:
--   The BN construction uses the kernel gram is Completely Positive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Main.lean#L85-L102
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Main.lean#L85-L102

import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Definitions.hex_e6.hex_28.Def_BN_Kernel_Signs
import Definitions.hex_0f.hex_c1.Def_BN_Kernel_N
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)

theorem BN.kernel_gram_isCompletelyPositive {κ : Type*} [Fintype κ] [DecidableEq κ]
    (γ : ℝ) (hq : ∀ i, 0 < q i) (hγ : 0 < γ)
    (htmono : Monotone t) (htpos : ∀ i, 0 < t i)
    (x : κ → ℝ) (hx : ∀ j, 0 ≤ x j) :
    IsCompletelyPositive
      (fun j ℓ ↦ U t q γ (x j) ⬝ᵥ 𝒦 t q γ *ᵥ U t q γ (x ℓ)) := by sorry
