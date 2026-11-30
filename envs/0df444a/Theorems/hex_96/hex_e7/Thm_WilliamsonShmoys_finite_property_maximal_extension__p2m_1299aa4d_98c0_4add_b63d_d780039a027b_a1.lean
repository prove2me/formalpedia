-- Prove2me | Theorems.hex_96.hex_e7.Thm_WilliamsonShmoys_finite_property_maximal_extension__p2m_1299aa4d_98c0_4add_b63d_d780039a027b_a1
-- name    : WilliamsonShmoys.finite_property_maximal_extension__p2m_1299aa4d_98c0_4add_b63d_d780039a027b_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T01:43:02.360029+00:00
-- url     : https://prove2.me/theorems/96e712fb-ae4e-4431-bc7a-075ce29fc4b5
-- title:
--   Maximal extension in a finite partial order
-- statement:
--   In a finite partial order, any element satisfying a property has a maximal extension satisfying that property.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib

set_option autoImplicit false

theorem WilliamsonShmoys.finite_property_maximal_extension__p2m_1299aa4d_98c0_4add_b63d_d780039a027b_a1 {α : Type} [Fintype α] [PartialOrder α] (P : α → Prop) (a : α) (ha : P a) : ∃ b : α, a ≤ b ∧ P b ∧ ∀ c : α, b ≤ c → P c → c = b := by sorry
