-- Prove2me | Theorems.hex_60.hex_b2.Thm_CasiniHuerta_Geometry_polygon_vertex_log
-- name    : CasiniHuerta.Geometry.polygon_vertex_log
-- status  : Open
-- author  : @naimengye
-- created : 2026-11-25T18:31:28.11596+00:00
-- url     : https://prove2.me/theorems/60b2c76e-77a8-474b-a81d-4a6980034333
-- title:
--   Eq. (36) — logarithmic coefficient $s_E$ of the extensive entropy of a polygon in $D=3$ (corrected: $C_3(1+(\pi-x)\cot x)$ per vertex)
-- statement:
--   Three space-time dimensions, conformal extensive theory with $C\equiv c = C(0)$, so $F\equiv c$ and, by (28), $H(l) = -C_3/l^2$ with $C_3 = c/4$. Let $P\subseteq\mathbb R^2$ be the closed region bounded by a simple polygon with vertices $v_1,\dots,v_n$ and interior angles $x_i\in(0,2\pi)$, $x_i\ne\pi$. Let
--   $$S_\epsilon(P) = \tfrac12 I(P,-P_\epsilon) = \tfrac12\int_P dx\int_{-P_\epsilon}dy\,\frac{c}{|x-y|^4}$$
--   be the entropy with cutoff (29). Then there are constants $a, b$ such that
--   $$S_\epsilon(P) - \frac{a}{\epsilon} - s\log\epsilon\ \longrightarrow\ b\qquad(\epsilon\to0^+),\qquad s = \sum_i s_E(x_i),\quad s_E(x) = C_3\big(1 + (\pi - x)\cot x\big).$$
--
--   The coefficient $s$ of the logarithmic term (34)–(35) is universal; comparing $s_E$ with the free scalar, free Dirac and holographic angular functions shows that none of those theories is extensive.
--
--   **Formalization Note** Straight angles are excluded because Lean's $\cot\pi = 0$; every polygon can be described without vertices of angle $\pi$.
--
--   Differences from the source:
--   - correction: s_E = 2 C₃ (1 + (π − x) cot x), 'C₃ a constant corresponding to the ultraviolet fixed point' → s_E = C₃ (1 + (π − x) cot x) with C₃ = C(0)/4 the constant C_D of (28) at D = 3; reason: the paper never defines its C₃; with C₃ = C_D of (28) the printed factor 2 is wrong. Evidence: numerical evaluation of (27) with H = −C₃/l² for the square, an equilateral and a right isosceles triangle gives log ε coefficients 3.99999, 6.62758, 7.71236 (C₃ = 1, fit over ε = 1.25·10⁻⁴…2·10⁻³) against C₃ Σ(1 + (π − x_i) cot x_i) = 4, 6.62760, 7.71239; planning checks of an L-shaped hexagon (reflex vertex 3π/2) and a dart agree likewise; the printed form holds only if the paper's C₃ means C(0)/8. No case is excluded
--   - reading: the logarithmic contribution of a plane angular sector; s = Σ_i s(x_i) (35) → for a simple polygon, ∃ a, b with S_ε − a/ε − s log ε → b; reason: in D = 3 the entropy expands as a perimeter term ∝ 1/ε, the vertex term s log ε and a finite part; (35) sums the sector contributions over the vertices
--   - encoding: vertices of a polygonal set → simple polygons with interior angles x_i ∈ (0, 2π), x_i ≠ π; reason: a vertex of angle π is not a vertex; excluding it avoids Lean's cot π = 0 and excludes no polygon
-- source:
--   Casini & Huerta, Remarks on the entanglement entropy for disconnected regions, arXiv:0812.1773v2 (JHEP 2009; preprint basis), p. 7 (PDF 7), Eq. (34); p. 8 (PDF 8), Eqs. (35)–(36)

import Mathlib
import Definitions.hex_de.hex_29.Def_CasiniHuerta_Current_hFunction
import Definitions.hex_b5.hex_55.Def_CasiniHuerta_Geometry_Hyperplane
import Definitions.hex_7c.hex_93.Def_CasiniHuerta_Geometry_Polygon

open Filter Topology CasiniHuerta.Current

namespace CasiniHuerta.Geometry

/-- arXiv:0812.1773v2, Eqs. (34)–(36), pp. 7–8 (PDF 7–8), with the vertex coefficient corrected.
Three space-time dimensions, conformal extensive theory with `C = c` (so `F = c` and, by (28),
`C₃ = c/4`). For a simple polygon `P` with vertices `v_i` and interior angles
`x_i ∈ (0, 2π)`, `x_i ≠ π`, the entropy `S_ε(P) = (1/2) I(P, -P_ε)` (29) of the extensive function
satisfies, for some constants `a, b`,
`S_ε(P) - a/ε - s log ε → b` as `ε → 0⁺`, with `s = ∑_i C₃ (1 + (π - x_i) cot x_i)`.

Formalization Note: the paper prints `s_E = 2 C₃ (1 + (π - x) cot x)` with "`C₃` a constant
corresponding to the ultraviolet fixed point"; with `C₃` the constant `C_D` of (28) at `D = 3`
the per-vertex coefficient is `C₃ (1 + (π - x) cot x)` (see the item's differences). Straight
angles are excluded because Lean's `cot π = 0`; a polygon never needs a vertex of angle `π`. -/
theorem polygon_vertex_log (c : ℝ) (n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin 2))
    (P : Set (EuclideanSpace ℝ (Fin 2))) (hP : IsSimplePolygon n v P) (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Set.Ioo 0 (2 * Real.pi)) (hxπ : ∀ i, x i ≠ Real.pi)
    (hang : ∀ i, HasInteriorAngle P (v i) (x i)) :
    ∃ a b : ℝ, Tendsto
      (fun ε => cutoffEntropy 3 (fun _ => c) P ε - a / ε -
        (∑ i, conformalConst 3 c * (1 + (Real.pi - x i) * Real.cot (x i))) * Real.log ε)
      (𝓝[>] 0) (𝓝 b) := by sorry

end CasiniHuerta.Geometry
