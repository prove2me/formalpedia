-- Prove2me | Theorems.hex_ba.hex_e5.Thm_BN_kernel_lemma
-- name    : BN.kernel_lemma
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:32.157131+00:00
-- url     : https://prove2.me/theorems/bae52303-e2dd-54ea-b277-785b23d6880e
-- title:
--   BN: kernel lemma
-- statement:
--   For `x ≥ 0`, the auxiliaries satisfy `N ≥ 1`, `P ≥ 0`, `Z ≥ 0`, and
--   the factorization `eq:factor` holds.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Main.lean#L33-L44
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Main.lean#L33-L44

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

theorem BN.kernel_lemma (γ : ℝ) (hq : ∀ i, 0 < q i) (hγ : 0 < γ)
    (htmono : Monotone t) (htpos : ∀ i, 0 < t i) {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ N t q x ∧ 0 ≤ P t q x ∧ 0 ≤ Z t q γ x ∧
      ∀ y : ℝ,
        U t q γ x ⬝ᵥ 𝒦 t q γ *ᵥ U t q γ y =
          N t q x * N t q y / (Δ t q * D2 t q) +
            2 * P t q x * P t q y / (a0 t q * D2 t q) +
              Z t q γ x * Z t q γ y / (γ * a0 t q * (γ + a0 t q)) := by sorry
