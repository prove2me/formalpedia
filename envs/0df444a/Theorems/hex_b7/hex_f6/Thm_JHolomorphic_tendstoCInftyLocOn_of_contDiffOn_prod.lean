-- Prove2me | Theorems.hex_b7.hex_f6.Thm_JHolomorphic_tendstoCInftyLocOn_of_contDiffOn_prod
-- name    : JHolomorphic.tendstoCInftyLocOn_of_contDiffOn_prod
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-15T22:54:52.325256+00:00
-- url     : https://prove2.me/theorems/b7f6058a-f4b8-58ce-b17d-7fded7af6827
-- title:
--   Smooth dependence on a parameter gives C-infinity-loc convergence
-- statement:
--   Let $\Lambda$, $X$, $Y$ be real normed spaces, $O\subseteq X$ open, and $G:\Lambda\times X\to Y$ a map which is $C^\infty$ on $\Lambda\times O$. If $p_k\to p_0$ in $\Lambda$, then $G(p_k,\cdot)\to G(p_0,\cdot)$ in $C^\infty_{loc}(O)$: for every compact $K\subseteq O$ and every $m\ge 0$, the $m$-th derivatives $D^m_x G(p_k,\cdot)$ converge to $D^m_x G(p_0,\cdot)$ uniformly on $K$.
--
--   This is used to pass from a smooth family of almost complex structures $p\mapsto J_p$ to $C^\infty_{loc}$ convergence $J_{p_k}\to J_{p_0}$, the hypothesis of compactness theorems for pseudoholomorphic maps.
--
--   **Formalization Note** The three spaces live in `Type`. Convergence is `JHolomorphic.TendstoCInftyLocOn`, with `iteratedFDeriv` of the maps `G p : X → Y`.
-- source:
--   Standard (calculus with parameters); used for HWZ, Properties of pseudoholomorphic curves in symplectisations III (1999), Section 11

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace JHolomorphic

open Metric Filter Topology Set
open scoped ContDiff

/-- Dependence on a parameter in `C^∞_loc`. Let `Λ`, `X`, `Y` be real normed spaces, `O ⊆ X` open, and
`G : Λ → X → Y` such that `(p, x) ↦ G p x` is `C^∞` on `Λ × O`. If `p k → p₀`, then `G (p k) → G p₀` in
`C^∞_loc(O)`: every derivative converges uniformly on every compact subset of `O`. -/
theorem tendstoCInftyLocOn_of_contDiffOn_prod {Λ X Y : Type} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (G : Λ → X → Y) (O : Set X) (hO : IsOpen O)
    (hG : ContDiffOn ℝ ∞ (fun q : Λ × X => G q.1 q.2) (univ ×ˢ O)) (p : ℕ → Λ) (p₀ : Λ)
    (hp : Tendsto p atTop (𝓝 p₀)) :
    TendstoCInftyLocOn (fun k => G (p k)) (G p₀) O := by
  sorry

end JHolomorphic
