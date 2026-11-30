-- Prove2me | Theorems.hex_4f.hex_01.Thm_BN_kernel_gram_eq
-- name    : BN.kernel_gram_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:35:37.421339+00:00
-- url     : https://prove2.me/theorems/4f0168ea-c8b1-59c7-bc57-66a4126df5c1
-- title:
--   BN: kernel gram eq
-- statement:
--   The BN construction uses the kernel gram eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Main.lean#L72-L83
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Main.lean#L72-L83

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

theorem BN.kernel_gram_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (γ : ℝ) (hq : ∀ i, 0 < q i) (hγ : 0 < γ) (x : κ → ℝ) :
    (fun j ℓ ↦ U t q γ (x j) ⬝ᵥ 𝒦 t q γ *ᵥ U t q γ (x ℓ)) =
      kernelCoeffN t q • vecMulVec (fun j ↦ N t q (x j)) (fun j ↦ N t q (x j)) +
        kernelCoeffP t q • vecMulVec (fun j ↦ P t q (x j)) (fun j ↦ P t q (x j)) +
          kernelCoeffZ t q γ •
            vecMulVec (fun j ↦ Z t q γ (x j)) (fun j ↦ Z t q γ (x j)) := by sorry
