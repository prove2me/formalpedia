-- Prove2me | Theorems.hex_58.hex_f5.Thm_HurewiczSketchV2_exists_collapsed_cw_model
-- name    : HurewiczSketchV2.exists_collapsed_cw_model
-- status  : Open
-- author  : @mathandai2026
-- created : 2026-12-09T19:49:57.576989+00:00
-- url     : https://prove2.me/theorems/58f51c70-2ffa-50c2-935e-d4a637734393
-- title:
--   An $(n+1)$-connected space has a CW model with one $0$-cell and no cells in dimensions $1,\dots,n+1$
-- statement:
--   Let $X$ be an $(n+1)$-connected space: $\pi_k(X,x')$ is trivial for all $k\le n+1$ and all base points $x'$ (for $k=0$ this says $X$ is path connected), and fix $x\in X$. Then there is a Hausdorff CW complex $Z$ with a point $z$ such that
--
--   - $Z$ has exactly one $0$-cell and no cells of dimension $1,\dots,n+1$;
--   - $\pi_{n+2}(Z,z)\cong\pi_{n+2}(X,x)$ and $H_{n+2}(Z;\mathbb Z)\cong H_{n+2}(X;\mathbb Z)$.
--
--   Proof idea: by CW approximation (Hatcher, Prop. 4.13 and the remark after it), an $(n+1)$-connected space has a CW approximation $f\colon Z\to X$ built from a single $0$-cell by attaching cells of dimension $\ge n+2$ only. A weak equivalence induces isomorphisms on all homotopy groups and on singular homology (Hatcher, Prop. 4.21). Since $X$ is path connected, $\pi_{n+2}(X,f(z))\cong\pi_{n+2}(X,x)$.
--
--   **Formalization Note**
--
--   - **Cells.** A CW structure on the whole space is `Topology.CWComplex (Set.univ : Set Z)` from Mathlib. "A single $0$-cell" is `Subsingleton (CWComplex.cell univ 0)`, and "no cells in dimensions $1,\dots,n+1$" is `IsEmpty (CWComplex.cell univ m)` for $0<m<n+2$. Mathlib's CW definition does not include the Hausdorff axiom, so `T2Space Z` is added; with it, `Z` is a classical CW complex.
--   - **Homotopy and homology.** $\pi_{n+2}$ is `HomotopyGroup.Pi (n + 2)`, written additively via `Additive`. $H_{n+2}(-;\mathbb Z)$ is `SP4Homology.H`, Mathlib's singular homology with coefficients in $\mathbb Z$.
--   - **Conclusion.** The CW structure is part of the existential, so the cell types are written with the structure `hC` passed explicitly. The isomorphisms are bare `AddEquiv`s; they need not be induced by a map.
-- source:
--   A. Hatcher, Algebraic Topology, Cambridge University Press, 2002, §4.1: Proposition 4.13 (CW approximation) and the remark that an n-connected X has a CW approximation with a single 0-cell and no other cells of dimension ≤ n, p. 352–353; Proposition 4.21 (weak equivalences induce isomorphisms on homology), p. 356.

import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.CWComplex.Classical.Basic
import Definitions.hex_f0.hex_6e.Def_SP4Homology

set_option autoImplicit false

namespace HurewiczSketchV2

/-- **CW model with collapsed `(n+1)`-skeleton.** Let `X` be `(n+1)`-connected. Then there is a
Hausdorff CW complex `Z` with a single `0`-cell and no cells in dimensions `1, …, n+1`, together
with isomorphisms `π_{n+2}(Z,z) ≅ π_{n+2}(X,x)` and `H_{n+2}(Z;ℤ) ≅ H_{n+2}(X;ℤ)`. -/
theorem exists_collapsed_cw_model (n : ℕ) (X : Type) [TopologicalSpace X] (x : X)
    (hconn : ∀ k : ℕ, k ≤ n + 1 → ∀ x' : X, Subsingleton (HomotopyGroup.Pi k X x')) :
    ∃ (Z : TopCat) (z : Z) (_ : T2Space Z) (hC : Topology.CWComplex (Set.univ : Set Z)),
      Subsingleton (@Topology.CWComplex.cell Z _ Set.univ hC 0) ∧
      (∀ m : ℕ, 0 < m → m < n + 2 → IsEmpty (@Topology.CWComplex.cell Z _ Set.univ hC m)) ∧
      Nonempty (Additive (HomotopyGroup.Pi (n + 2) Z z) ≃+
        Additive (HomotopyGroup.Pi (n + 2) X x)) ∧
      Nonempty (SP4Homology.H (n + 2) Z ≃+ SP4Homology.H (n + 2) X) := by
  sorry

end HurewiczSketchV2
