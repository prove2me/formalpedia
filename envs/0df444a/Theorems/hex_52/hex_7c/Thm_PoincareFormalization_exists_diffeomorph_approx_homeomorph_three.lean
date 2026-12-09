-- Prove2me | Theorems.hex_52.hex_7c.Thm_PoincareFormalization_exists_diffeomorph_approx_homeomorph_three
-- name    : PoincareFormalization.exists_diffeomorph_approx_homeomorph_three
-- status  : Open
-- author  : @mathandai2026
-- created : 2026-12-09T13:19:34.857652+00:00
-- url     : https://prove2.me/theorems/527c8a37-d4be-5e27-9b82-4ee2b9c22d40
-- title:
--   Homeomorphisms between smooth $3$-manifolds are approximated by diffeomorphisms (Moise–Bing)
-- statement:
--   This is the approximation theorem of Moise and Bing for homeomorphisms between $3$-manifolds.
--
--   Let $M$ and $N$ be smooth ($C^\infty$) $3$-manifolds without boundary, both Hausdorff and second countable. Let:
--
--   1. $h\colon M\to N$ be a homeomorphism;
--   2. $U\subseteq N\times N$ be a neighbourhood of the diagonal $\Delta_N=\{(y,y) : y\in N\}$.
--
--   Then there is a $C^\infty$ diffeomorphism $g\colon M\to N$ such that
--
--   $$
--   \big(h(x),\,g(x)\big)\in U \qquad \text{for every } x\in M.
--   $$
--
--   Equivalently, $h$ is a limit of diffeomorphisms in the uniform topology on maps $M\to N$, also called the strong $C^0$ topology. The basic neighbourhoods of $h$ in this topology are the sets $\{g : (h(x),g(x))\in U \text{ for all } x\in M\}$, where $U$ ranges over the neighbourhoods of $\Delta_N$; no compactness is assumed. For example, if $d$ is a metric inducing the topology of $N$ and $\varepsilon\colon M\to(0,\infty)$ is continuous, then $U=\{(y,y') : d(y,y')<\varepsilon(h^{-1}(y))\}$ is a neighbourhood of $\Delta_N$, which gives a diffeomorphism $g$ with $d\big(g(x),h(x)\big)<\varepsilon(x)$ for all $x$, with an error that may tend to $0$ at infinity.
--
--   This is the basic smoothing theorem for $3$-manifolds: in dimension $3$, homeomorphisms are diffeomorphisms up to an arbitrarily small perturbation. It implies that every topological $3$-manifold admits a smooth structure (`PoincareFormalization.exists_smooth_structure_three`), and it allows classification results up to homeomorphism to be transferred to classification up to diffeomorphism.
--
--   **Formalization Note** Both manifolds are modelled on $\mathbb R^3$ = `EuclideanSpace ℝ (Fin 3)` with the model `𝓡 3` and smoothness order $\infty$, and the diffeomorphism is Mathlib's `Diffeomorph` (`M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N`). "Neighbourhood of the diagonal" is `U ∈ 𝓝ˢ (Set.diagonal N)`: $U$ contains an open set containing $\Delta_N$. Only the first sentence of the source theorem is formalized; its relative version (taking $g=h$ near a closed set over which $h$ is already a diffeomorphism) is not part of this statement.
-- source:
--   J. Pardon, Smoothing finite group actions on three-manifolds, arXiv:1901.11127v2 [math.GT] (2020), https://arxiv.org/abs/1901.11127, Section 4.2 (Smoothing theory for three-manifolds), Theorem 4.6, first sentence (every homeomorphism between smooth three-manifolds is a uniform limit of diffeomorphisms); the uniform topology (aka the strong C^0 topology) is defined in Section 1, p. 1, by neighbourhoods of the diagonal, without assuming compactness. Pardon attributes Theorem 4.6 to E. E. Moise, Affine structures in 3-manifolds. V. The triangulation theorem and Hauptvermutung, Ann. of Math. (2) 56 (1952), 96-114, Theorem 2, and R. H. Bing, An alternative proof that 3-manifolds can be triangulated, Ann. of Math. (2) 69 (1959), 37-65, Theorem 8; alternative proofs in P. B. Shalen, A "piecewise-linear" method for triangulating 3-manifolds, Adv. in Math. 52 (1984), 34-80, Approximation Theorem, and A. J. S. Hamilton, The triangulation of 3-manifolds, Quart. J. Math. Oxford Ser. (2) 27 (1976), 63-70, Theorem 1. Also stated in J. W. Morgan and G. Tian, Ricci Flow and the Poincare Conjecture, Clay Mathematics Monographs 3 (2007), Introduction, p. 5, footnote 1, https://arxiv.org/abs/math/0607607.

import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real

set_option autoImplicit false

open scoped Manifold ContDiff Topology

namespace PoincareFormalization

theorem exists_diffeomorph_approx_homeomorph_three
    (M N : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (h : M ≃ₜ N) (U : Set (N × N)) (hU : U ∈ 𝓝ˢ (Set.diagonal N)) :
    ∃ g : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, ∀ x, (h x, g x) ∈ U := by sorry

end PoincareFormalization
