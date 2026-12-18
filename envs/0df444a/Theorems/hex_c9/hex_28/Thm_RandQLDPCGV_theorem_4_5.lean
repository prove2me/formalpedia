-- Prove2me | Theorems.hex_c9.hex_28.Thm_RandQLDPCGV_theorem_4_5
-- name    : RandQLDPCGV.theorem_4_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:47.116197+00:00
-- url     : https://prove2.me/theorems/c928a196-ec00-58c5-b6ff-15c55410f1e8
-- title:
--   Theorem 4.5 — randomly concatenated not-too-degenerate codes approach the GV bound
-- statement:
--   Fix a prime $p$ and rates $R,r\in(0,1)$ with
--   $$R<1-2H_{p^2}\big(1-p^{r-1}\big).$$
--   For every $\varepsilon>0$ there are $\eta\in(0,1]$ (the range of Definition 3.4), $\zeta>0$, an integer $n_0$, $c>0$ and $n_1$ such that the following holds. Let $n_{\rm inn}\ge n_0$ with $m=rn_{\rm inn}\in\mathbb N$, let $n\ge n_1$ with $Rn\in\mathbb N$, and let $L_{\rm out}\le\mathbb F_p^{2mn}$ be an $[[n,Rn,d]]_{p^m}$ code that is $\eta$-degenerate below some integer $d_0\ge(1-\zeta)\frac{1-R}2n$. Then every code of Random Model 2 has rate $rR$, and with probability at least $1-e^{-cn}$ over the independent random inner codes the concatenated code has relative distance at least $\delta_{\rm GV}(p,rR)-\varepsilon$.
--
--   Concatenating any sufficiently non-degenerate outer code with random inner codes thus reaches the stabilizer GV bound.
--
--   Differences from the source:
--   - generalization: "a family of [[n, Rn, d]]_{p^m} outer codes … with probability 1 − exp(−Ω_ε(n))" → constants c, n_1 uniform over all such outer codes and all n_inn ≥ n_0; reason: the uniform statement implies the statement for each family; the proof gives uniform constants
--   - reading: m = r n_inn → hypothesis (m : ℝ) = r n_inn with m ∈ ℕ; reason: m is a dimension; Theorem 5.8 uses rational r
--   - reading: δ_GV(rR) → δ_GV(p, rR) = H_{p²}^{-1}((1 − rR)/2); reason: the p-ary stabilizer GV bound
--   - reading: d_0 ≥ (1 − ζ)(1 − R)n/2 with η-degeneracy below d_0 → an integer d_0 with 1 ≤ d_0 ≤ d (Definition 3.4); reason: Definition 3.4 requires an integer 1 ≤ d_0 ≤ d
--   - encoding: Pr over the random model → uniform probability |{x ∈ S : E(x)}|/|S| over the finite sample space S of the model; reason: all the paper's random choices are uniform over finite sets
--   - encoding: distance d (a minimum, undefined when L^⊥ = L) → d ∈ ℕ∞ with d = ∞ when L^⊥ = L; "distance at least x" as: every v ∈ L^⊥ \ L has weight ≥ x; reason: Lean convention; same instances
-- source:
--   Mittal, Srivastava, Tulsiani, Wootters, Random Quantum LDPC Codes Approaching the Gilbert–Varshamov Bound, arXiv:2610.02648v1, Theorem 4.5, p. 18 (PDF 20)

import Mathlib
import Definitions.hex_80.hex_5d.Def_RandQLDPCGV_Concat

namespace RandQLDPCGV

/-- Theorem 4.5 (arXiv:2610.02648v1, p. 18): fix a prime `p` and rates `R, r ∈ (0,1)` with
`R < 1 − 2H_{p²}(1 − p^{r−1})`. For every `ε > 0` there are `η ∈ (0,1]`, `ζ > 0` and `n₀` such that, for every
`n_inn ≥ n₀` with `m = r n_inn ∈ ℕ`, every large `n` and every `[[n, Rn, d]]_{p^m}` outer code that is
`η`-degenerate below some `d₀ ≥ (1 − ζ)(1 − R)n/2`, the Random-Model-2 concatenation has rate `rR`
and, with probability at least `1 − exp(−c n)`, relative distance at least `δ_GV(p, rR) − ε`. -/
theorem theorem_4_5 {p : ℕ} [Fact p.Prime] (R r : ℝ) (hR0 : 0 < R) (hR1 : R < 1)
    (hr0 : 0 < r) (hr1 : r < 1) (hRr : R < 1 - 2 * Hq (p ^ 2) (1 - (p : ℝ) ^ (r - 1)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ η ζ : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < ζ ∧ ∃ n₀ : ℕ, ∃ c > 0, ∃ n₁ : ℕ,
      ∀ ninn ≥ n₀, ∀ m : ℕ, (m : ℝ) = r * ninn → ∀ n ≥ n₁, ∀ k : ℕ, (k : ℝ) = R * n →
      ∀ Lout : Submodule (ZMod p) (QV p (Fin n × Fin m)), IsStabCode Lout k →
      ∀ d₀ : ℕ, (1 - ζ) * (1 - R) / 2 * n ≤ d₀ → IsDegenerateBelow Lout d₀ η →
        (∀ Ψ ∈ model2Space p (Fin n) (Fin m) (Fin ninn), IsIsotropic (model2Code Lout Ψ) ∧
          Module.finrank (ZMod p) (model2Code Lout Ψ) + m * k = n * ninn) ∧
        1 - Real.exp (-c * n) ≤ unifProb (model2Space p (Fin n) (Fin m) (Fin ninn))
          (fun Ψ => DistAtLeast wt (model2Code Lout Ψ) ((deltaGV p (r * R) - ε) * (n * ninn))) := by sorry

end RandQLDPCGV
