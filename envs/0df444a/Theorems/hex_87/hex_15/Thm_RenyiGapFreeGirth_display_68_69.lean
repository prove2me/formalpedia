-- Prove2me | Theorems.hex_87.hex_15.Thm_RenyiGapFreeGirth_display_68_69
-- name    : RenyiGapFreeGirth.display_68_69
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:39.679476+00:00
-- url     : https://prove2.me/theorems/8715dada-4731-5ee2-b9e4-f619f6b8a360
-- title:
--   Displays (68)-(69): $w\prec v_{\gamma,K}$, $w^{\otimes r}\prec v_{\gamma,K}^{\otimes r}$ and $H_{2+u}(w)$ in closed form
-- statement:
--   For all integers $k\ge1,\gamma\ge2$, $K=2\gamma k$: replacing each pair $(2/K^2,0)$ in $v_{\gamma,K}$ by $(1/K^2,1/K^2)$ is doubly stochastic, hence $w\prec v_{\gamma,K}$ and $w^{\otimes r}\prec v_{\gamma,K}^{\otimes r}$ for every $r\ge1$ (68); and for every real $u\ge0$,
--   $$H_{2+u}(w)=2\log K-\frac{\log(K^u+1-1/K)}{1+u}.\qquad(69)$$
--
--   Differences from the source:
--   - reading: w^{⊗r} ≺ v^{⊗r} = λ(Z_0) (68) → w^{⊗r} ≺ v^{⊗r}; the identification v^{⊗r} = λ(Z_0) is Proposition 4.3; reason: the second equality in (68) restates (63), which is its own item
-- source:
--   Zhen, Chen, Wang, Closed-Form Arbitrary-Gap Rényi Nonadditivity Above Any Positive Order via Direct Products of Free Groups and High-Girth Graphs, arXiv:2610.06533v1, Displays (68)-(69), comparison vector w (pp. 16-17), p. 16

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
import Definitions.hex_fb.hex_02.Def_RenyiGapFreeGirth_FreeModel

open Matrix
open scoped ComplexOrder

namespace RenyiGapFreeGirth

/-- **Displays (68)-(69)**, arXiv:2610.06533v1, pp. 16-17. Replacing each pair
`(2/K², 0)` in `v_{γ,K}` by `(1/K², 1/K²)` is doubly stochastic, hence `w ≺ v_{γ,K}` and
`w^{⊗r} ≺ v_{γ,K}^{⊗r}` (68); and for `u ≥ 0`,
`H_{2+u}(w) = 2 log K − log(K^u + 1 − 1/K)/(1 + u)` (69). -/
theorem display_68_69 (k γ : ℕ) (hk : 1 ≤ k) (hγ : 2 ≤ γ) :
    Majorized (wProf k γ) (vProf k γ) ∧
    (∀ r : ℕ, 1 ≤ r → Majorized (vecPow (wProf k γ) r) (vecPow (vProf k γ) r)) ∧
    (∀ u : ℝ, 0 ≤ u →
      renyiVec ((2 + u : ℝ) : WithTop ℝ) (wProf k γ) =
        2 * Real.log (Kof k γ)
          - Real.log ((Kof k γ : ℝ) ^ u + 1 - 1 / (Kof k γ)) / (1 + u)) := by sorry

end RenyiGapFreeGirth
