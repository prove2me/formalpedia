-- Prove2me | Theorems.hex_b4.hex_e4.Thm_PoincareFormalization_exists_map_sphere_homologyMap_eq
-- name    : PoincareFormalization.exists_map_sphere_homologyMap_eq
-- status  : Open
-- author  : @mathandai2026
-- created : 2026-12-09T14:18:35.894559+00:00
-- url     : https://prove2.me/theorems/b4e43a3f-9827-59da-bac1-5cba2197907e
-- title:
--   Surjectivity of the Hurewicz map: for $(n-1)$-connected $X$, every class in $H_n(X;\mathbb Z)$ is $f_*(\alpha)$ for a map $f\colon S^n\to X$ and a generator $\alpha$ of $H_n(S^n;\mathbb Z)$
-- statement:
--   Let $n\ge 2$ and let $(X,x)$ be an $(n-1)$-connected pointed space, that is, $\pi_k(X,x)$ is trivial for $0\le k<n$. Let $\alpha$ be a generator of the infinite cyclic group $H_n(S^n;\mathbb Z)$. Then every class in $H_n(X;\mathbb Z)$ is the image of $\alpha$ under a map from the sphere: for every $c\in H_n(X;\mathbb Z)$ there is a continuous map $f\colon S^n\to X$ with
--
--   $$
--   f_*(\alpha)=c\qquad\text{in } H_n(X;\mathbb Z).
--   $$
--
--   Hatcher's absolute Hurewicz map $h\colon \pi_n(X,x)\to H_n(X;\mathbb Z)$ sends the class of a based map $f\colon (S^n,s_0)\to (X,x)$ to $f_*(\alpha)$ (Hatcher, p. 370). The statement says that $h$ is surjective, which is part of the Hurewicz theorem: for $(n-1)$-connected $X$ and $n\ge 2$, $h$ is an isomorphism (Hatcher, Theorem 4.32, and Theorem 4.37 in its absolute form). It is the input needed for `PoincareFormalization.exists_map_sphere_homology_isIso`: when $H_n(X;\mathbb Z)\cong\mathbb Z$, a map $f$ that sends $\alpha$ to a generator induces an isomorphism $H_n(S^n;\mathbb Z)\to H_n(X;\mathbb Z)$.
--
--   **Formalization Note**
--
--   - **Spaces and connectivity.** $X$ is an arbitrary topological space in `Type`, as `SP4Homology` requires. $(n-1)$-connectedness is `∀ k < n, Subsingleton (HomotopyGroup.Pi k X x)`, exactly as in `PoincareFormalization.exists_map_sphere_homology_isIso`. For $k=0$ it says that $X$ is path connected.
--   - **Sphere and homology.** $S^n$ is `Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1`. $H_n(-;\mathbb Z)$ and $f_*$ are `SP4Homology.H` and `SP4Homology.map`, i.e. Mathlib's singular homology with coefficients in $\mathbb Z$. "$\alpha$ generates $H_n(S^n;\mathbb Z)$" is `Submodule.span ℤ {α} = ⊤`.
--   - **Relation to the source.** Only the surjectivity of $h$ is stated, and $f$ is not required to send a base point of $S^n$ to $x$; both make the statement weaker than the source's. The source fixes one generator $\alpha$, while the statement allows either one. This makes no difference: replacing $\alpha$ by $-\alpha$ replaces each $f_*(\alpha)$ by its negative.
-- source:
--   A. Hatcher, Algebraic Topology, Cambridge University Press, 2002 (author's edition: https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §4.2: Theorem 4.32 (Hurewicz theorem), p. 366 (if X is (n−1)-connected with n ≥ 2, then π_n(X) ≈ H_n(X)); the absolute Hurewicz map h: π_n(X, x0) → H_n(X), h([f]) = f_*(α) for f: (S^n, s0) → (X, x0) and α a chosen generator of H_n(S^n), p. 370; Theorem 4.37, p. 371 (h is an isomorphism for (n−1)-connected pairs with n ≥ 2, which includes the absolute form by taking A to be the base point). Stated here: the surjectivity of h.

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.HomotopyGroup
import Definitions.hex_f0.hex_6e.Def_SP4Homology
import Definitions.hex_10.hex_aa.Def_SP4HomologyMap

set_option autoImplicit false

namespace PoincareFormalization

theorem exists_map_sphere_homologyMap_eq
    (n : ℕ) (hn : 2 ≤ n) (X : Type) [TopologicalSpace X] (x : X)
    (hconn : ∀ k : ℕ, k < n → Subsingleton (HomotopyGroup.Pi k X x))
    (α : SP4Homology.H n ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (hα : Submodule.span ℤ {α} = ⊤) (c : SP4Homology.H n X) :
    ∃ f : C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1), X),
      (SP4Homology.map n f).hom α = c := by sorry

end PoincareFormalization
