-- Prove2me | Theorems.hex_b8.hex_3e.Thm_AlgebraicGeometry_connectedComponentIn_fibre_mem_nhds_of_smooth
-- name    : AlgebraicGeometry.connectedComponentIn_fibre_mem_nhds_of_smooth
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:03:26.863481+00:00
-- url     : https://prove2.me/theorems/b83e2a9f-50bc-577c-a8f0-e3eadb92fff3
-- title:
--   $X^0$ is a neighbourhood of each of its points, noetherian case
-- statement:
--   For $f:X\to Y$ with a section $\sigma$ ($f\circ\sigma=\mathrm{id}$), $X^0$ denotes the set of points $x$ lying in the connected component of the fibre $f^{-1}(f(x))$ that contains $\sigma(f(x))$. Let $f:X\to Y$ be smooth and quasi-compact with $X$, $Y$ noetherian and a section $\sigma$. Every $x\in X^0$ has $X^0$ as a neighbourhood.
-- source:
--   Stacks Project, chapter More on Morphisms (chapter PDF compiled 2026-07-14), Lemma 29.5 (tag 055Q), p. 87. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.connectedComponentIn_fibre_mem_nhds_of_smooth
    {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] [QuasiCompact f] [IsNoetherian Y] [IsNoetherian X]
    (σ : Y ⟶ X) (hσ : σ ≫ f = 𝟙 Y) (x : X)
    (hx0 : x ∈ connectedComponentIn (f ⁻¹' {f x}) (σ (f x))) :
    {z : X | z ∈ connectedComponentIn (f ⁻¹' {f z}) (σ (f z))} ∈ nhds x := by sorry
