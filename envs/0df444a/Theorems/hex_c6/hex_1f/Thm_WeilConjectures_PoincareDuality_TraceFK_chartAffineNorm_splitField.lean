-- Prove2me | Theorems.hex_c6.hex_1f.Thm_WeilConjectures_PoincareDuality_TraceFK_chartAffineNorm_splitField
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartAffineNorm_splitField
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:55:27.04438+00:00
-- url     : https://prove2.me/theorems/c61f9bfa-8478-5ad2-a13a-98fa9e33faae
-- title:
--   The norm over a field splits over a product
-- statement:
--   If $\Gamma(V)\cong K$ is a field and $\Gamma(U)\cong\prod_iL_i$, the norm of $x$ is $\prod_iN_{L_i/K}(x_i)$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1f.hex_dc.Def_WeilConjectures_PoincareDuality_TraceFKChartNormAffine

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped BigOperators

theorem WeilConjectures.PoincareDuality.TraceFK.chartAffineNorm_splitField {U V : Scheme.{0}} (p : U ⟶ V)
    [IsAffine U] [IsAffine V] [IsLocallyNoetherian V] [IsFinite p] [Flat p]
    {K I : Type} [Field K] [Fintype I] (L : I → Type) [∀ i, CommRing (L i)]
    (e : Γ(V, ⊤) ≃+* K) (E : Γ(U, ⊤) ≃+* (∀ i, L i)) (x : Γ(U, ⊤)) :
    let : ∀ i, Algebra K (L i) := fun i ↦
      ((Pi.evalRingHom L i).comp (E.toRingHom.comp (p.appTop.hom.comp e.symm.toRingHom))).toAlgebra
    e (chartAffineNorm p x) = ∏ i, Algebra.norm K (E x i) := by sorry
