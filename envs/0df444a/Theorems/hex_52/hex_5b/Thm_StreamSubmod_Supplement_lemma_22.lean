-- Prove2me | Theorems.hex_52.hex_5b.Thm_StreamSubmod_Supplement_lemma_22
-- name    : StreamSubmod.Supplement.lemma_22
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-11-26T21:45:07.63831+00:00
-- url     : https://prove2.me/theorems/525bce42-5521-5bdc-8172-d84c6279d458
-- title:
--   Lemma 22: if $\|\hat x\|_1=k$ then $F(\hat x)\ge c\tau$
-- statement:
--   Let $V$ be a finite ground set, $f:2^V\to\mathbb R_{\ge0}$ a non-negative submodular function, $k\ge1$, $p\in(0,1)$, $c>0$ and $0\le\tau\le f(\mathrm{OPT})$, where $f(\mathrm{OPT})=\max\{f(S):|S|\le k\}$. Run Algorithm 3 (StreamProcessExtension, simplified) with parameters $(p,c)$ and estimate $\tau$ on a stream presenting every element of $V$ exactly once, in an arbitrary order, and let $\hat x$ be its final fractional solution. Let $F$ be the multilinear extension of $f$. If $\|\hat x\|_1=k$, then
--
--   $$
--   F(\hat x)\ \ge\ c\tau .
--   $$
--
--   This handles the case in which the fractional solution fills up the budget $k$.
--
--   Differences from the source:
--   - generalization: Appendix C assumes an estimate τ with (1 − ε/8)·f(OPT) ≤ τ ≤ f(OPT) (p.21) → 0 ≤ τ ≤ f(OPT); reason: the result does not involve ε, and since f ≥ 0 the section's window implies 0 ≤ τ ≤ f(OPT), so the Lean statement covers every τ the paper allows
--   - encoding: the elements of V arrive one at a time, in an arbitrary order → a duplicate-free list σ containing every element of E (IsStream), for every such list; reason: this is a single pass over V; no arrival order is excluded
--   - encoding: k is a cardinality bound, never stated to be positive → the hypothesis 1 ≤ k; reason: this excludes only k = 0, where the threshold cτ/k of Algorithm 3 is undefined
-- source:
--   Alaluf, Ene, Feldman, Nguyen & Suh, An Optimal Streaming Algorithm for Submodular Maximization with a Cardinality Constraint, arXiv:1911.12959v3, Lemma 22, p.23

import Mathlib
import Definitions.hex_4a.hex_2c.Def_NonmonotoneSubmod_Shared_Submodular
import Definitions.hex_cc.hex_e6.Def_NonmonotoneSubmod_Shared_F
import Definitions.hex_e5.hex_f2.Def_StreamSubmod_optVal
import Definitions.hex_4c.hex_5e.Def_StreamSubmod_IsStream
import Definitions.hex_d3.hex_1e.Def_StreamSubmod_Supplement_Basic
import Definitions.hex_17.hex_19.Def_StreamSubmod_Supplement_Algorithm3

namespace StreamSubmod.Supplement

open NonmonotoneSubmod.Shared StreamSubmod in
/-- Lemma 22 (Alaluf, Ene, Feldman, Nguyen & Suh, arXiv:1911.12959v3, p.23): if `‖x̂‖₁ = k`, then
`F(x̂) ≥ cτ`.

**Formalization Note.** `x̂ = alg3Run f k p c τ σ` is the final fractional solution of Algorithm 3
on the stream `σ`. Appendix C assumes `(1 − ε/8) · f(OPT) ≤ τ ≤ f(OPT)` (p.21); this result does
not involve `ε` and is stated under `0 ≤ τ ≤ f(OPT)`, which that assumption implies. -/
theorem lemma_22 {E : Type} [Fintype E] [DecidableEq E] (f : Finset E → ℝ)
    (hf0 : ∀ S, 0 ≤ f S) (hf : Submodular f) (k : ℕ) (hk : 1 ≤ k) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) (c : ℝ) (hc : 0 < c)
    (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ optVal f k) (σ : List E) (hσ : IsStream σ) :
    let xh := alg3Run f k p c τ σ
    l1 xh = (k : ℝ) → c * τ ≤ F f xh := by sorry

end StreamSubmod.Supplement
