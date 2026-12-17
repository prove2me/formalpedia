-- Prove2me | Theorems.hex_80.hex_58.Thm_LeftoverQKD_proposition_9
-- name    : LeftoverQKD.proposition_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:23.420914+00:00
-- url     : https://prove2.me/theorems/805840e0-118c-5cd6-b0c4-3c37864cf941
-- title:
--   Proposition 9 — the sampling-failure probability of any error law independent of $\Pi$ is at most $\varepsilon_{\mathrm{pe}}(\nu)$
-- statement:
--   Let $Z=(Z_1,\dots,Z_m)$ be binary random variables with an arbitrary law, $m=k+n$, and let $\Pi$ be a uniformly random $k$-subset of $[m]$, independent of $Z$. Then (B2)
--   $$\Pr\Big[\tfrac1k\textstyle\sum_{i\in\Pi}Z_i<Q_{\mathrm{tol}}\ \text{and}\ \tfrac1n\sum_{i\notin\Pi}Z_i\ge Q_{\mathrm{tol}}+\nu\Big]\le\varepsilon_{\mathrm{pe}}(\nu).$$
--
--   Differences from the source:
--   - encoding: $Z$ and $\Pi$ independent → the joint law `P.bind (fun z => (uniformSubset k n).map (z, ·))` of an arbitrary law `P` on patterns and the uniform $k$-subset; reason: this is the product law, i.e. independence
--   - generalization: round counts $m=k+n$ (the rates $\frac1k\sum$, $\frac1n\sum$ are undefined at $k=0$ or $n=0$) → every $k,n\in\mathbb N$, rounds `Fin (k + n)`, with Lean's $x/0=0$ at $k=0$ or $n=0$; reason: the Lean statement covers the source's case $k,n\ge1$ verbatim and adds the degenerate cases, where the same event predicate is used throughout
-- source:
--   Tan, Regula, Tomamichel, Making the most of leftovers: Improved privacy amplification for quantum key distribution, arXiv:2609.38306v1, Proposition 9, p. 22

import Mathlib
import Definitions.hex_25.hex_19.Def_LeftoverQKD_Sampling

open scoped ENNReal

set_option autoImplicit false

namespace LeftoverQKD

/-- **Proposition 9** (arXiv:2609.38306v1, p. 22). Let `Z = (Z_1, …, Z_m)` be binary random variables
with an arbitrary law `P` on `{0,1}^m` (`m = k + n`) and let `Π` be a uniformly random `k`-subset of
`[m]`, independent of `Z` (the joint law is `P ⊗ uniform`). Then
`Pr[(1/k) Σ_{i∈Π} Z_i < Q_tol and (1/n) Σ_{i∉Π} Z_i ≥ Q_tol + ν] ≤ ε_pe(ν)` (B2). -/
theorem proposition_9 (k n : ℕ) (Qtol ν : ℝ) (P : PMF (Fin (k + n) → Bool)) :
    (P.bind fun z => (uniformSubset k n).map fun s => (z, s)).toOuterMeasure
        {p | failEvent k n Qtol ν p.1 p.2.1} ≤ epsPe k n Qtol ν := by sorry

end LeftoverQKD
