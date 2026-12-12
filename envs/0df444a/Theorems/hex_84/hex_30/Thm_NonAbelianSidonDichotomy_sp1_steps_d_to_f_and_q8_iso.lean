-- Prove2me | Theorems.hex_84.hex_30.Thm_NonAbelianSidonDichotomy_sp1_steps_d_to_f_and_q8_iso
-- name    : NonAbelianSidonDichotomy.sp1_steps_d_to_f_and_q8_iso
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:46:01.775582+00:00
-- url     : https://prove2.me/theorems/8430cd55-e794-5dce-8118-fc9183fbd041
-- title:
--   Sp1 steps d to f and q8 iso: Theorem 20: Complete Steps (d)-(f) of Theorem 5.1(2) in Lean 4.36.0!
-- statement:
--   Theorem 20: Complete Steps (d)-(f) of Theorem 5.1(2) in Lean 4.36.0!
--       For EVERY finite non-abelian group Gops : GroupOps (Fin n) with sigma_SP(G) = 1
--       (witnessed by non-commuting i, j):
--         (d) Centralizer index 2; (e) Conjugacy class {i, i*c};
--         (f1) Injective homomorphism Q_8 -> G; (f2) Exact 4-coset covering;
--         (f3) Constructive elementary abelian 2-subgroup E <= Z(G) with Q_8 x E ~= G!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianSidonDichotomy.sp1_steps_d_to_f_and_q8_iso` from `lean/NonAbelianSidonDichotomy.lean` (`ARR-2026-6FBAMYYPW39E3VW3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Abelian Sidon Sets in Finite Groups: Involution Obstructions, Generalized Dihedral Collapse, Dicyclic Separation, and Complete Classification of Strict Prod", AIRR.SCIENCE record ARR-2026-6FBAMYYPW39E3VW3, https://airr.science/papers/ARR-2026-6FBAMYYPW39E3VW3/ — lean/NonAbelianSidonDichotomy.lean#L2005-L2432

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem NonAbelianSidonDichotomy.sp1_steps_d_to_f_and_q8_iso {n : Nat} (Gops : GroupOps (Fin n))
    (hsp : ∀ x y : Fin n, Gops.mul x y ≠ Gops.mul y x → Gops.mul x x = Gops.mul y y)
    (i j : Fin n) (hij : Gops.mul i j ≠ Gops.mul j i) :
    let c := Gops.mul i i
    let k := Gops.mul i j
    let E : Fin n → Bool := buildCenterComplement Gops c n (Nat.le_refl n)
    (∀ y u : Fin n, Gops.mul i y = Gops.mul y i → Gops.mul y u ≠ Gops.mul u y →
      IsCentral Gops (Gops.mul i y)) ∧
    (∀ g : Fin n, Gops.mul (Gops.mul g i) (Gops.inv g) = i ∨
                  Gops.mul (Gops.mul g i) (Gops.inv g) = Gops.mul i c) ∧
    (∀ a b : Fin 8, q8Embed Gops i j (q8Ops.mul a b) =
      Gops.mul (q8Embed Gops i j a) (q8Embed Gops i j b)) ∧
    (∀ a b : Fin 8, q8Embed Gops i j a = q8Embed Gops i j b → a = b) ∧
    (∀ g : Fin n, IsCentral Gops g ∨ IsCentral Gops (Gops.mul i g) ∨
                  IsCentral Gops (Gops.mul j g) ∨ IsCentral Gops (Gops.mul k g)) ∧
    (E Gops.one = true ∧
     (∀ e : Fin n, E e = true → IsCentral Gops e ∧ Gops.mul e e = Gops.one) ∧
     (∀ e1 e2 : Fin n, E e1 = true → E e2 = true → E (Gops.mul e1 e2) = true) ∧
     (∀ q1 q2 : Fin 8, ∀ e1 e2 : Fin n, E e1 = true → E e2 = true →
       Gops.mul (Gops.mul (q8Embed Gops i j q1) e1) (Gops.mul (q8Embed Gops i j q2) e2) =
       Gops.mul (q8Embed Gops i j (q8Ops.mul q1 q2)) (Gops.mul e1 e2)) ∧
     (∀ q1 q2 : Fin 8, ∀ e1 e2 : Fin n, E e1 = true → E e2 = true →
       Gops.mul (q8Embed Gops i j q1) e1 = Gops.mul (q8Embed Gops i j q2) e2 →
       q1 = q2 ∧ e1 = e2) ∧
     (∀ g : Fin n, ∃ q : Fin 8, ∃ e : Fin n, E e = true ∧ Gops.mul (q8Embed Gops i j q) e = g)) := by sorry
