-- Prove2me | Theorems.hex_75.hex_06.Thm_FiniteMagmaE677_t223_affine_uniform_QA
-- name    : FiniteMagmaE677.t223_affine_uniform_QA
-- status  : Proved
-- author  : @omegaestable
-- created : 2026-11-29T01:40:07.185364+00:00
-- url     : https://prove2.me/theorems/75066d50-0d1e-55eb-9f27-ef81ba15ef93
-- title:
--   T223 — All-prime affine uniform rows over $Q_A$
-- statement:
--   Let $p$ be prime and $Q_A=(\mathbb F_7,u*v=v+4u+1)$. Give $\mathbb F_p\times Q_A$ the multiplication
--
--   $$
--   (i,u)*(j,v)=\bigl(a_{4u+1}i+b_{4u+1}j+c_{4u+1},\;u*v\bigr),
--   $$
--
--   with every $b_s\ne0$. If the resulting magma satisfies E677, then all seven triples $(a_s,b_s,c_s)$ are equal and the magma satisfies E255. Hence it is a direct product of a prime-field affine E677 magma with $Q_A$.
-- source:
--   T223, theory/03-lifting/AFFINE_UNIFORM_QA_ALL_PRIMES.md, opening theorem and “Constants and product conclusion”, 2026-11-12.

import Definitions.hex_28.hex_99.Def_E677TheoremSeries

set_option autoImplicit false

theorem FiniteMagmaE677.t223_affine_uniform_QA
    (p : ℕ) [Fact p.Prime] (a b c : ZMod 7 → ZMod p) :
    E677TheoremSeries.T223Conclusion p a b c := by sorry
