-- Prove2me | Theorems.hex_c0.hex_96.Thm_WeilConjectures_TraceFormula_Finiteness_exists_chart_vanishingIdeal
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_chart_vanishingIdeal
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:58.352975+00:00
-- url     : https://prove2.me/theorems/c0967f91-5ac7-5ad4-a8eb-3c6ac7d19413
-- title:
--   An affine chart of a reduced closed subscheme
-- statement:
--   Let $\iota:\operatorname{Spec}N\to X$ be an open immersion, $S\subset X$ closed with $\iota^{-1}(S)=V(g)$. Then $\operatorname{Spec}(N/\sqrt{(g)})$ maps by an open immersion $\kappa$ into the reduced subscheme on $S$, compatibly with $\iota$, with image the preimage of the image of $\iota$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.TraceFormula.Finiteness.exists_chart_vanishingIdeal {X : Scheme.{0}} {N : Type} [CommRing N]
    (ι : Spec (.of N) ⟶ X) [IsOpenImmersion ι] (S : TopologicalSpace.Closeds X) (g : N)
    (hS : ι ⁻¹' (S : Set X) = {x | g ∈ x.asIdeal}) :
    ∃ κ : Spec (.of (N ⧸ (Ideal.span {g}).radical)) ⟶
        (Scheme.IdealSheafData.vanishingIdeal S).subscheme,
      IsOpenImmersion κ ∧
      κ ≫ (Scheme.IdealSheafData.vanishingIdeal S).subschemeι =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ≫ ι ∧
      Set.range κ = (Scheme.IdealSheafData.vanishingIdeal S).subschemeι ⁻¹' Set.range ι := by sorry
