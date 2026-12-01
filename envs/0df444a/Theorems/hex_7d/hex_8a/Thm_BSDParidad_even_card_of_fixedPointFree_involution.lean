-- Prove2me | Theorems.hex_7d.hex_8a.Thm_BSDParidad_even_card_of_fixedPointFree_involution
-- name    : BSDParidad.even_card_of_fixedPointFree_involution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:02:59.749953+00:00
-- url     : https://prove2.me/theorems/7d8a9a8d-a192-54a8-90b1-257805fc5cd5
-- title:
--   BSDParidad: even card of fixed Point Free involution
-- statement:
--   Un Finset con una involución SIN puntos fijos tiene cardinal PAR.
--       No encontrado en Mathlib (se buscó `card_modEq_card_fixedPoints` y
--       variantes de `MulAction`, ninguna aplica sin montar una acción de
--       grupo completa) — demostrado aquí por inducción fuerte en `S.card`,
--       quitando el par {x, f x} en cada paso.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDParidad.lean#L36-L105
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDParidad.lean#L36-L105

import Mathlib.Tactic
import Definitions.hex_60.hex_50.Def_BSDParidad
set_option autoImplicit true
open BSDParidad

theorem BSDParidad.even_card_of_fixedPointFree_involution {α : Type*} [DecidableEq α] :
    ∀ S : Finset α, ∀ f : α → α, (∀ x ∈ S, f x ∈ S) → (∀ x ∈ S, f (f x) = x) →
      (∀ x ∈ S, f x ≠ x) → Even S.card := by sorry
