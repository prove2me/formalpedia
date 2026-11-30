-- Prove2me | Theorems.hex_80.hex_25.Thm_CasiniHuerta_Geometry_long_distance_limit
-- name    : CasiniHuerta.Geometry.long_distance_limit
-- status  : Proved
-- author  : @naimengye
-- created : 2026-11-25T18:31:27.18109+00:00
-- url     : https://prove2.me/theorems/80255f3c-9370-4ee2-a985-9293b358dab9
-- title:
--   Eq. (49) — long-distance limit $I(A,B)\sim C(0)\,\mathrm{Vol}(A)\mathrm{Vol}(B)/L^{2(D-1)}$
-- statement:
--   Conformal extensive theory with $C\equiv c = C(0)$ in $D\ge2$ dimensions, so that for sets in one space-like hyperplane $I(A,B) = \int_A\int_B c\,|x-y|^{-2(D-1)}\,dx\,dy$ by (13), (15). Let $A, B\subseteq\mathbb R^{D-1}$ be bounded measurable sets and $e$ a unit vector. Then
--   $$L^{2(D-1)}\,I(A, B+Le)\ \longrightarrow\ C(0)\,\mathrm{Vol}(A)\,\mathrm{Vol}(B)\qquad(L\to\infty), \qquad (49)$$
--   and the limit is the same for every direction $e$ and when $A$ and $B$ are replaced by independently rotated copies.
--
--   For free massless fields the corresponding coefficient need not have this product structure or this rotation invariance, which is another test of extensivity.
--
--   Differences from the source:
--   - reading: I(A, B) ∼ C(0) Vol(A) Vol(B) / L^{2(D−1)} → L^{2(D−1)} I(A, B + L e) → c Vol(A) Vol(B) as L → ∞; reason: ∼ is asymptotic equality of the leading term
--   - generalization: A, B spatial sets in the same hyperplane → any bounded measurable A, B ⊆ ℝ^{D−1}; reason: the limit needs only boundedness; the paper's sets are instances
-- source:
--   Casini & Huerta, Remarks on the entanglement entropy for disconnected regions, arXiv:0812.1773v2 (JHEP 2009; preprint basis), p. 11 (PDF 11), Section 4.6, Eq. (49) and the following sentence

import Mathlib
import Definitions.hex_b5.hex_55.Def_CasiniHuerta_Geometry_Hyperplane

open Filter Topology MeasureTheory

namespace CasiniHuerta.Geometry

/-- arXiv:0812.1773v2, Eq. (49), p. 11 (PDF 11). Conformal extensive theory with `C = c` in
`D ≥ 2` dimensions; `A, B` bounded measurable sets in one space-like hyperplane `ℝ^{D-1}`, `e` a
unit vector. When `B` is translated by `L e`,
`I(A, B + L e) ∼ C(0) Vol(A) Vol(B) / L^{2(D-1)}`, i.e.
`L^{2(D-1)} I(A, B + L e) → c Vol(A) Vol(B)` as `L → ∞`. The limit is the same for every direction
of separation and when `A` and `B` are replaced by independently rotated copies. -/
theorem long_distance_limit (D : ℕ) (hD : 2 ≤ D) (c : ℝ)
    (A B : Set (EuclideanSpace ℝ (Fin (D - 1)))) (hA : Bornology.IsBounded A)
    (hAm : MeasurableSet A) (hB : Bornology.IsBounded B) (hBm : MeasurableSet B)
    (e : EuclideanSpace ℝ (Fin (D - 1))) (he : ‖e‖ = 1) :
    Tendsto (fun L : ℝ => L ^ (2 * (D - 1)) * hyperplaneMI D (fun _ => c) A ((· + L • e) '' B))
      atTop (𝓝 (c * (volume A).toReal * (volume B).toReal)) ∧
    ∀ (R₁ R₂ : EuclideanSpace ℝ (Fin (D - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (D - 1)))
      (e' : EuclideanSpace ℝ (Fin (D - 1))), ‖e'‖ = 1 →
      Tendsto (fun L : ℝ =>
          L ^ (2 * (D - 1)) * hyperplaneMI D (fun _ => c) (R₁ '' A) ((· + L • e') '' (R₂ '' B)))
        atTop (𝓝 (c * (volume A).toReal * (volume B).toReal)) := by sorry

end CasiniHuerta.Geometry
