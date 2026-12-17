-- Prove2me | Theorems.hex_bb.hex_cd.Thm_MultiunitProphetEVT_lemma_C_1
-- name    : MultiunitProphetEVT.lemma_C_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:55:53.079483+00:00
-- url     : https://prove2.me/theorems/bbcd994e-9569-57a5-bdce-2d235edce029
-- title:
--   Lemma C.1 — normalized recursion $V_j(n)/U(n)\to g_j$
-- statement:
--   Let $\gamma\in(0,1)$, $U\in RV_\gamma$ and $\beta=(1-\gamma)/\gamma$. Let $R$ be nonnegative and nonincreasing (on $[0,\infty)$) with
--   $$\frac{nR(U(n)y)}{U(n)}\longrightarrow\frac{\gamma}{1-\gamma}\,y^{-\beta}\quad\text{locally uniformly for }y\in(0,\infty).$$
--   Let $V_0(n)\equiv0$, $0\le V_{j-1}(n)\le V_j(n)$, and $V_j(n)=V_j(n-1)+R\big(V_j(n-1)-V_{j-1}(n-1)\big)$ for every $j\ge1$ (and $n\ge2$). If $V_j(n)=O(U(n))$ for every $j$, then $V_j(n)/U(n)\to g_j$ for every $j$, where $g_0=0$ and $g_j>g_{j-1}$ is the unique solution of
--   $$g_j=\frac1{1-\gamma}\,(g_j-g_{j-1})^{-\beta}.$$
--
--   Differences from the source:
--   - generalization: R nonnegative and nonincreasing → 0 ≤ R t and R antitone, for t ≥ 0; reason: R is only evaluated at V_j(n−1) − V_{j−1}(n−1) ≥ 0; in the application R(t) = ∫_t^∞ F̄ on [0, ∞); a weaker hypothesis than printed, so the Lean statement implies the printed lemma
--   - generalization: (59) for every fixed j ≥ 1, no range of n → (59) for every j ≥ 1 and n ≥ 2; reason: the range of Lemma 6.2, where (59) is applied (proof of Proposition 6.3, PDF 12); the conclusion is asymptotic in n; a weaker hypothesis than printed, so the Lean statement implies the printed lemma
--   - encoding: U ∈ RV_γ, U : (0, ∞) → (0, ∞) → IsRegVar Uf γ with Uf : ℝ → ℝ; reason: Lean convention; values on (−∞, 0] unused
--   - encoding: g_j > g_{j−1} is the unique solution → ∃ g with g 0 = 0, g (j−1) < g j, g j solves the equation, every solution x > g (j−1) equals g j; reason: existence and uniqueness, as printed
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, Lemma C.1, p. A13 (PDF 32)

import Mathlib
import Definitions.hex_fd.hex_7c.Def_MultiunitProphetEVT_RegVar

namespace MultiunitProphetEVT

open Filter Set Asymptotics

/-- **Lemma C.1** (Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value
Asymptotics, arXiv:2602.18756v2, Lemma C.1, p. A13 (PDF 32)). Let `γ ∈ (0, 1)`, `U ∈ RV_γ`,
`β := (1 − γ)/γ`. Suppose `R` is nonnegative and nonincreasing and
`n R(U(n) y)/U(n) → γ/(1 − γ) · y^{−β}` locally uniformly for `y ∈ (0, ∞)`. Suppose `V_0(n) ≡ 0`,
`0 ≤ V_{j−1}(n) ≤ V_j(n)`, and `V_j(n) = V_j(n − 1) + R(V_j(n − 1) − V_{j−1}(n − 1))` for every
fixed `j ≥ 1`. If `V_j(n) = O(U(n))` for every fixed `j`, then `V_j(n)/U(n) → g_j`, where `g_0 = 0`
and `g_j > g_{j−1}` is the unique solution of `g_j = (g_j − g_{j−1})^{−β}/(1 − γ)`.

**Formalization Note.**
* `U` and `R` are functions `ℝ → ℝ`; `U ∈ RV_γ` is `IsRegVar U γ` (Definition 6.1). `R` is only
  ever evaluated at the nonnegative arguments `V_j − V_{j−1}`, so "nonnegative and nonincreasing"
  is required on `[0, ∞)`.
* `V j n` is `V_j(n)`. The recursion (59) carries no range of `n` in the source; it is assumed
  for `n ≥ 2`, the range of Lemma 6.2 where it is applied (the conclusion is asymptotic, so any
  eventual range gives the same statement).
* "Locally uniformly for `y ∈ (0, ∞)`" is Mathlib's `TendstoLocallyUniformlyOn … atTop (Ioi 0)`.
* The conclusion gives a sequence `g` with `g 0 = 0`, and for each `j ≥ 1`: `g (j−1) < g j`,
  `g j` solves the equation, and every solution `x > g (j−1)` equals `g j` (uniqueness); and
  `V_j(n)/U(n) → g_j` for every `j`. -/
theorem lemma_C_1 (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 1) (Uf : ℝ → ℝ) (hU : IsRegVar Uf γ)
    (R : ℝ → ℝ) (hR0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ R t) (hRanti : AntitoneOn R (Ici 0))
    (hRlim : TendstoLocallyUniformlyOn (fun (n : ℕ) (y : ℝ) => (n : ℝ) * R (Uf n * y) / Uf n)
      (fun y : ℝ => γ / (1 - γ) * y ^ (-((1 - γ) / γ))) atTop (Ioi 0))
    (V : ℕ → ℕ → ℝ) (hV0 : ∀ n : ℕ, V 0 n = 0)
    (hVmono : ∀ j : ℕ, 1 ≤ j → ∀ n : ℕ, 0 ≤ V (j - 1) n ∧ V (j - 1) n ≤ V j n)
    (hVrec : ∀ j : ℕ, 1 ≤ j → ∀ n : ℕ, 2 ≤ n →
      V j n = V j (n - 1) + R (V j (n - 1) - V (j - 1) (n - 1)))
    (hVO : ∀ j : ℕ, (fun n : ℕ => V j n) =O[atTop] (fun n : ℕ => Uf n)) :
    ∃ g : ℕ → ℝ, g 0 = 0 ∧
      (∀ j : ℕ, 1 ≤ j → g (j - 1) < g j ∧
        g j = (g j - g (j - 1)) ^ (-((1 - γ) / γ)) / (1 - γ) ∧
        ∀ x : ℝ, g (j - 1) < x → x = (x - g (j - 1)) ^ (-((1 - γ) / γ)) / (1 - γ) → x = g j) ∧
      ∀ j : ℕ, Tendsto (fun n : ℕ => V j n / Uf n) atTop (nhds (g j)) := by sorry

end MultiunitProphetEVT
