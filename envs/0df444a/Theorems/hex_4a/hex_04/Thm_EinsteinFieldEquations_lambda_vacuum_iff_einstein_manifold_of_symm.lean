-- Prove2me | Theorems.hex_4a.hex_04.Thm_EinsteinFieldEquations_lambda_vacuum_iff_einstein_manifold_of_symm
-- name    : EinsteinFieldEquations.lambda_vacuum_iff_einstein_manifold_of_symm
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-06T16:28:08.180366+00:00
-- url     : https://prove2.me/theorems/4a04d212-f839-5b3f-9440-86b12b3c88e6
-- title:
--   Vacuum equations with cosmological constant: $R_{ab} = \Lambda g_{ab}$ (symmetric metric)
-- statement:
--   **Vacuum equations with a cosmological constant.** Let $g$ be a metric whose matrix is symmetric and invertible at $x$, and let $\Lambda, \kappa$ be real. Then $g$ satisfies the Einstein field equations at $x$ with cosmological constant $\Lambda$ and vanishing stress–energy tensor if and only if
--
--   $$R_{ab}(x) \;=\; \Lambda\, g_{ab}(x) \qquad \text{for all } a,b \in \{0,1,2,3\}.$$
--
--   This is the source's statement that in the case of a nonzero cosmological constant the vacuum equations read $R_{\mu\nu} = \Lambda g_{\mu\nu}$; metrics with Ricci tensor proportional to the metric are the Einstein manifolds.
-- source:
--   Wikipedia, "Einstein field equations", https://en.wikipedia.org/wiki/Einstein_field_equations, section "Vacuum field equations" (nonzero cosmological constant; Einstein manifolds)

import Definitions.hex_d1.hex_67.Def_efe_geometry

namespace EinsteinFieldEquations

theorem lambda_vacuum_iff_einstein_manifold_of_symm (g : Tensor2Field) (Lam kappa : ℝ) (x : Coord)
    (hg : IsUnit (g x).det) (hsymm : (g x).IsSymm) :
    SatisfiesEFE g Lam kappa (fun _ => 0) x ↔
      ∀ a b : Fin 4, ricci g a b x = Lam * (g x) a b := by sorry

end EinsteinFieldEquations
