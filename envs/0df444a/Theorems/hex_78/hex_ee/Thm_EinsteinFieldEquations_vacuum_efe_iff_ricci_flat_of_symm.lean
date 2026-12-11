-- Prove2me | Theorems.hex_78.hex_ee.Thm_EinsteinFieldEquations_vacuum_efe_iff_ricci_flat_of_symm
-- name    : EinsteinFieldEquations.vacuum_efe_iff_ricci_flat_of_symm
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-06T16:28:09.511706+00:00
-- url     : https://prove2.me/theorems/78eeee68-8859-5087-b9c3-205973732118
-- title:
--   Vacuum field equations are Ricci-flatness (symmetric metric)
-- statement:
--   **Vacuum field equations.** Let $g$ be a metric whose matrix is symmetric and invertible at the point $x$. Then $g$ satisfies the Einstein field equations at $x$ with vanishing cosmological constant and vanishing stress–energy tensor if and only if its Ricci tensor vanishes at $x$:
--
--   $$G_{ab}(x) = 0 \ \text{ for all } a,b \qquad\Longleftrightarrow\qquad R_{ab}(x) = 0 \ \text{ for all } a,b.$$
--
--   This is the source's statement that setting $T = 0$ in the trace-reversed field equations gives the Einstein vacuum equations $R_{\mu\nu} = 0$, whose solutions are the Ricci-flat metrics.
-- source:
--   Wikipedia, "Einstein field equations", https://en.wikipedia.org/wiki/Einstein_field_equations, section "Vacuum field equations" (Einstein vacuum equations $R_{\mu\nu} = 0$; Ricci-flat manifolds)

import Definitions.hex_d1.hex_67.Def_efe_geometry

namespace EinsteinFieldEquations

theorem vacuum_efe_iff_ricci_flat_of_symm (g : Tensor2Field) (kappa : ℝ) (x : Coord)
    (hg : IsUnit (g x).det) (hsymm : (g x).IsSymm) :
    SatisfiesEFE g 0 kappa (fun _ => 0) x ↔ ∀ a b : Fin 4, ricci g a b x = 0 := by sorry

end EinsteinFieldEquations
