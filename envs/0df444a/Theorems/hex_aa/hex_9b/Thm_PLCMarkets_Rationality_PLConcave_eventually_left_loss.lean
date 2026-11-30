-- Prove2me | Theorems.hex_aa.hex_9b.Thm_PLCMarkets_Rationality_PLConcave_eventually_left_loss
-- name    : PLCMarkets.Rationality.PLConcave.eventually_left_loss
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:07:23.917067+00:00
-- url     : https://prove2.me/theorems/aa9bdf07-cfbf-5fa9-a359-fd122d0a67ff
-- title:
--   Left marginal loss of a piecewise-linear concave function
-- statement:
--   **Left-hand marginal loss of a piecewise-linear concave function.**
--
--   Let $f$ be piecewise linear and concave on $\mathbb R_{\ge0}$, with breakpoints $B_k=a_1+\dots+a_k$, slopes $c_1\ge\dots\ge c_m$ on the bounded segments and $c_\infty$ on the unbounded one. Let $\tau$ be a piece that is partly bought at $x$ (a bounded segment $[B_{k-1},B_k]$ with $B_{k-1}<x$, or the unbounded segment when $B_m<x$), with slope $c_\tau$. Then for all sufficiently small $\varepsilon>0$,
--   $$f(x)-f(x-\varepsilon)\;\le\;c_\tau\,\varepsilon .$$
--
--   The left derivative of $f$ at $x$ is the slope of the last segment reached by $x$, which by concavity is at most the slope of any bought piece. Together with the right-hand gain this gives the exchange argument: an optimal buyer cannot gain by moving money from a bought piece to a non-full piece of higher bang per buck.
-- source:
--   Vazirani–Yannakakis, Market Equilibrium under Separable, Piecewise-Linear, Concave Utilities, J. ACM 58(3) Article 10 (2011), https://doi.org/10.1145/1970392.1970394, §3.1 (p. 10:7): forced / flexible / undesirable segments and bang per buck; used in the proof of Theorem 4.1 (p. 10:9)

import Mathlib
import Definitions.hex_a0.hex_43.Def_PLCMarkets_Rationality_PLPieces

open Filter Topology in
theorem PLCMarkets.Rationality.PLConcave.eventually_left_loss
    (f : PLCMarkets.Rationality.PLConcave) (x : ℝ)
    (σ : Option (Fin f.segs.length)) (hσ : f.IsDown x σ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), f.eval x - f.eval (x - ε) ≤ (f.pslope σ : ℝ) * ε := by sorry
