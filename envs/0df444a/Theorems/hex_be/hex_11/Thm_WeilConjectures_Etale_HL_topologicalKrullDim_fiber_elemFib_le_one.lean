-- Prove2me | Theorems.hex_be.hex_11.Thm_WeilConjectures_Etale_HL_topologicalKrullDim_fiber_elemFib_le_one
-- name    : WeilConjectures.Etale.HL.topologicalKrullDim_fiber_elemFib_le_one
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:36:51.605974+00:00
-- url     : https://prove2.me/theorems/be116a52-ca2c-586a-8e0c-1f3c964091fa
-- title:
--   Fibres of an elementary fibration have dimension at most one
-- statement:
--   An elementary fibration datum $D$ over a ring $B$ consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$. For an open immersion $e:W\to X$ and $s\in\operatorname{Spec}B$, the fibre of $f\circ e$ over $s$ has topological Krull dimension at most $1$.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 45.9 (tag 0ECG), p. 108. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2b.hex_f0.Def_WeilConjectures_P1Proper_ElemFib

set_option autoImplicit false
open WeilConjectures WeilConjectures.P1Proper
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.P1Proper.ElemFib

theorem WeilConjectures.Etale.HL.topologicalKrullDim_fiber_elemFib_le_one {B : Type} [CommRing B]
    (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e]
    (s : Spec (CommRingCat.of B)) :
    topologicalKrullDim ↥((e ≫ D.f).base ⁻¹' {s}) ≤ 1 := by sorry
