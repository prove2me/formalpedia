-- Prove2me | Theorems.hex_ba.hex_26.Thm_SimpleOmega94_sorting_and_batched_lookup
-- name    : SimpleOmega94.sorting_and_batched_lookup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T13:25:54.610313+00:00
-- url     : https://prove2.me/theorems/ba2654eb-77e3-5d51-818e-4f4a296d534f
-- title:
--   Subquadratic sorting and batched lookup from wide routing (Theorem 6.6(2)-(3))
-- statement:
--   Let $k$ be a field satisfying the wide-routing volume bound (Theorem 6.6(1)): for every $\zeta > 0$, there exist $a \ge 2$ and $C > 0$ such that
--   \[
--     \operatorname{vol}_k\bigl(\mathrm{Tag}(h, w)\bigr) \;\le\; C \cdot 2^h \cdot w \cdot h^\zeta
--     \qquad (\forall h \ge 1,\; w \ge h^a).
--   \]
--   Prove the subquadratic routing, stable sorting, and batched lookup bounds (Theorem 6.6(2)–(3)): there exists $\kappa \in (0, 1)$ such that:
--
--   1. **Subquadratic routing and stable sorting:** For every $c \ge 1$, there exists $C > 0$ such that for all $h \ge 1$,
--   \[
--     \operatorname{vol}_k\bigl(\mathrm{Tag}(h, w)\bigr) \;\le\; C \cdot 2^h \cdot h^{1 + \kappa}
--     \quad (w \le c h),
--     \qquad
--     \operatorname{vol}_k\bigl(\mathrm{Sort}(h, \ell_{\mathrm{key}}, v)\bigr) \;\le\; C \cdot 2^h \cdot h^{1 + \kappa}
--     \quad (\ell_{\mathrm{key}} + v \le c h).
--   \]
--   2. **Batched lookup over arbitrary extension fields:** There exists an absolute constant $C_{\mathrm{lk}} > 0$ (independent of $K, \iota, n_{\mathrm{ext}}, u, T$) such that for every field $K$ admitting a ring homomorphism $\iota : k \to K$ and every $K$-network $T$ whose vertex degrees are at most $u$,
--   \[
--     \operatorname{vol}_K\bigl(T^{\otimes 2^u}\bigr) \;\le\; C_{\mathrm{lk}} \cdot 2^u \cdot \operatorname{size}(T) \cdot (1 + u)^\kappa.
--   \]

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

namespace SimpleOmega94

/-- Subquadratic routing, stable sorting, and batched lookup from wide routing
(Theorem 6.6, Steps 2 and 3): given a field `k` satisfying the wide routing bound
`vol_k(Tag(h, w)) ≤ C · 2^h · w · h^ζ` for all `w ≥ h^a` (Theorem 6.6(1)), there exists
`κ ∈ (0, 1)` such that:
1. For every `c ≥ 1`, `Tag(h, w)` (for `w ≤ c * h`) and `Sort(h, lkey, v)` (for `lkey + v ≤ c * h`)
   have trivalent network volume `O_c(2^h · h^(1 + κ))` for all `h ≥ 1`.
2. There is an absolute constant `C_lk > 0` (independent of `K`, `ι`, `nExt`, `u`, `T`) such that
   for every field `K` admitting a ring homomorphism `ι : k →+* K` and every `K`-network `T` of
   maximum vertex degree at most `u`, the `2^u`-fold tensor power `T^{⊗ 2^u}` has trivalent volume
   at most `C_lk · 2^u · T.size · (1 + u)^κ`. -/
theorem sorting_and_batched_lookup
    (k : Type) [Field k]
    (hWide : ∀ ζ : ℝ, 0 < ζ →
      ∃ (a : ℕ) (C : ℝ), 2 ≤ a ∧ 0 < C ∧
        ∀ h w : ℕ, 1 ≤ h → h ^ a ≤ w →
          (netVol k (tagFun k h w) : ℝ) ≤ C * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
      (∀ c : ℕ, 1 ≤ c →
        ∃ C : ℝ, 0 < C ∧
          ∀ h : ℕ, 1 ≤ h →
            (∀ w : ℕ, w ≤ c * h →
              (netVol k (tagFun k h w) : ℝ) ≤ C * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ)) ∧
            (∀ lkey v : ℕ, lkey + v ≤ c * h →
              (netVol k (sortFun k h lkey v) : ℝ) ≤ C * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ))) ∧
      (∃ C_lk : ℝ, 0 < C_lk ∧
        ∀ (K : Type) [Field K], (k →+* K) → ∀ (nExt u : ℕ) (T : TensorNet K nExt),
          (∀ v : Fin T.numVerts, T.deg v ≤ u) →
          (netVol K (tensorPowFun (2 ^ u) T.eval) : ℝ) ≤
            C_lk * (2 ^ u : ℝ) * (T.size : ℝ) * ((1 + (u : ℝ)) ^ κ)) := by
  sorry

end SimpleOmega94
