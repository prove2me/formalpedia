-- Prove2me | Theorems.hex_85.hex_b8.Thm_QReverseShannon_lemma_7
-- name    : QReverseShannon.lemma_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:40:05.834736+00:00
-- url     : https://prove2.me/theorems/85b8168e-94e9-5c74-92e1-dbefc9d3d187
-- title:
--   Lemma 7 — covering lemma for unweighted channels (corrected: failure bound $2|X|r\,e^{-\gamma\varepsilon^2/2}$)
-- statement:
--   Let $E\subseteq X\times Y$ be a regular bipartite graph with $|E|>0$ and $\mathcal N(y|x)=1_{\Gamma(x)}(y)/|\Gamma(x)|$ its unweighted channel. Let $r,m$ be positive integers with $rm=|Y|$, $\gamma=m|E|/(|X||Y|)$ and $\varepsilon>0$. Choose a uniformly random partition of $Y$ into blocks $Y_1,\dots,Y_r$ of size $m$, and let $\tilde{\mathcal N}(y|x)=1_{\Gamma(x)}(y)/(r|\Gamma(x)\cap Y_{i(y)}|)$. Then, with probability at least $1-2|X|\,r\,e^{-\gamma\varepsilon^2/2}$, $\|\mathcal N(\cdot|x)-\tilde{\mathcal N}(\cdot|x)\|_1\le\varepsilon$ for all $x$.
--
--   Differences from the source:
--   - correction: probability ≥ 1 − 2r e^{−γε²} → probability ≥ 1 − 2|X| r e^{−γε²/2}; reason: the printed bound is false: X=[100], Y=[4000], Γ(x) the x-th block of 40 outputs, r=2, m=2000 (γ=20), ε=1/2 has failure probability ≈0.062 > 2r e^{−γε²}≈0.027; the proof (p. 16) bounds each of the |X|·r terms of (48) except with probability 2e^{−γε²/2} and takes the union bound over all (x, i)
--   - encoding: a random partition of Y into Y_1..Y_r of size m → a uniformly random bijection σ : Y ≃ [r]×[m] (block i(y) = first coordinate), probability = good count / total count; reason: the induced law of the ordered blocks is the uniform one
--   - encoding: regular bipartite graph defining a channel → hypothesis 0 < |E|; reason: excludes only the empty graph, where N(·|x) = 1_Γ(x)/|Γ(x)| is not a channel
--   - encoding: ε (an error tolerance) → 0 < ε; reason: the tolerance is positive in the paper's use; nondegeneracy only
-- source:
--   Bennett, Devetak, Harrow, Shor, Winter, The quantum reverse Shannon theorem and resource tradeoffs for simulating quantum channels, arXiv:0912.5537v5, Lemma 7, p. 15

import Definitions.hex_0f.hex_35.Def_QReverseShannon_Covering

/-!
Bennett, Devetak, Harrow, Shor, Winter, arXiv:0912.5537v5, Lemma 7, p. 15: "Consider a channel
`N : X → Y` with `N(y|x) = 1_{Γ(x)}(y)/|Γ(x)|` … Choose positive integers r, m such that `rm = |Y|`
and let `γ = m|E|/|X||Y|`. Choose a random partition of Y into subsets `Y_1, …, Y_r`, each of size m
… Define `Ñ(y|x) = 1_{Γ(x)}(y) / (r · |Γ(x) ∩ Y_{i(y)}|)` … Then it holds with probability
`≥ 1 − 2re^{−γε²}` that `‖N(·|x) − Ñ(·|x)‖₁ ≤ ε` for all x." (Corrected: the printed bound is false;
the proof's union bound over the `|X| r` pairs `(x, i)`, each failing with probability
`≤ 2e^{−γε²/2}`, gives `1 − 2|X| r e^{−γε²/2}`.)
-/

namespace QReverseShannon

/-- **Lemma 7 (covering lemma; corrected bound).** For a regular bipartite graph `E ⊆ X × Y` with
`|E| > 0`, positive integers `r, m` with `rm = |Y|`, `γ = m|E|/(|X||Y|)` and `ε > 0`, a uniformly
random ordered partition `σ : Y ≃ [r] × [m]` satisfies `‖N(·|x) − Ñ_σ(·|x)‖₁ ≤ ε` for all `x` with
probability at least `1 − 2|X| r e^{−γε²/2}` (natural exponential). -/
theorem lemma_7 {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (E : Finset (X × Y)) (hE : IsBiregular E) (hEpos : 0 < E.card) (r m : ℕ) (hr : 0 < r)
    (hm : 0 < m) (hrm : r * m = Fintype.card Y) (ε : ℝ) (hε : 0 < ε) :
    1 - 2 * (Fintype.card X : ℝ) * r *
        Real.exp (-((m * E.card / (Fintype.card X * Fintype.card Y) : ℝ) * ε ^ 2) / 2) ≤
      ((Finset.univ.filter (fun σ : Y ≃ Fin r × Fin m =>
          ∀ x, ∑ y, |unw E x y - covTilde E σ x y| ≤ ε)).card : ℝ) /
        (Fintype.card (Y ≃ Fin r × Fin m) : ℝ) := by sorry

end QReverseShannon
