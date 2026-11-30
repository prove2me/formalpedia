-- Prove2me | Theorems.hex_8c.hex_ae.Thm_Nikodym_MultiQuad_scaffold_of_dvd
-- name    : Nikodym.MultiQuad.scaffold_of_dvd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:27:37.400131+00:00
-- url     : https://prove2.me/theorems/8cae16e1-0b18-5951-a9f7-bb773b4c489f
-- title:
--   Multi Quad: scaffold of dvd
-- statement:
--   Blueprint K06: if `rⱼ ∣ ℓⱼ ℓ'ⱼ` for all `j`, the same data is a scaffold with the uniform
--   constant `K₀ = ∏ⱼ ℓⱼ ℓ'ⱼ`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Scaffold.lean#L73-L82
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Scaffold.lean#L73-L82

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a1.hex_26.Def_Nikodym_MultiQuadratic_Norm
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
import Definitions.hex_2e.hex_26.Def_Nikodym_MultiQuadratic_Scaffold
set_option autoImplicit true
open Nikodym Nikodym.MultiQuad
noncomputable section
open Finset
variable {m : ℕ} {r : Fin m → ℕ}

theorem Nikodym.MultiQuad.scaffold_of_dvd (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k))
    {F : Type*} [Field F] [Fintype F] (hp : (Fintype.card F).Prime)
    (s : Fin m → F) (hs : ∀ j, s j ^ 2 = (r j : F))
    (ℓ ℓ' : Fin m → ℕ) (hdvd : ∀ j, r j ∣ ℓ j * ℓ' j) (hℓ : ∀ j, 0 < ℓ j * ℓ' j) :
    Nikodym.Scaffold (monoBasis hr1 hsq hcop) (fun ε : Fin m → ℤˣ ↦ emb r ε) (reduce r s hs)
      (∏ j, ((ℓ j * ℓ' j : ℕ) : ℝ)) 1 := by sorry
