-- Prove2me | Theorems.hex_70.hex_67.Thm_PvsNP_TypedStackEffects_prefix_replacement_composition
-- name    : PvsNP.TypedStackEffects.prefix_replacement_composition
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T01:22:00.389415+00:00
-- url     : https://prove2.me/theorems/70671f8e-31a7-533f-a4df-3b54606ea935
-- title:
--   Composition of two typed stack-prefix replacements
-- statement:
--   Let a stack effect replace an initial top prefix $u$ by $v$, leaving the suffix unchanged. The relation obtained by first applying $(u,v)$ and then $(w,z)$ is the effect $(u,zr)$ when $v=wr$, is the effect $(ur,z)$ when $w=vr$, and is empty when $v$ and $w$ are incomparable under prefix. In Lean, the suffix $r$ is the appropriate list drop. This law permits exact checking of a concatenation of typed stack traces by comparing and cutting residual words.
-- source:
--   Mark V. Lawson, The polycyclic monoids and the Thompson groups, prefix replacement model for the polycyclic inverse monoid, https://pure.hw.ac.uk/ws/portalfiles/portal/45276267/POLY.pdf#page=3 . This statement writes the multiplication law as an equivalence of relations on finite stacks.

import Mathlib.Data.List.Infix

set_option autoImplicit false

theorem PvsNP.TypedStackEffects.prefix_replacement_composition {α : Type} (u v w z initial final : List α) :
    (∃ intermediate,
      (∃ tail, initial = u ++ tail ∧ intermediate = v ++ tail) ∧
      (∃ tail, intermediate = w ++ tail ∧ final = z ++ tail)) ↔
    ((w <+: v) ∧ ∃ tail, initial = u ++ tail ∧ final = (z ++ v.drop w.length) ++ tail) ∨
    ((v <+: w) ∧ ∃ tail, initial = (u ++ w.drop v.length) ++ tail ∧ final = z ++ tail) := by sorry
