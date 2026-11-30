-- Prove2me | Theorems.hex_d3.hex_a3.Thm_RecGaussColoring_Main_B1w_dense_progress
-- name    : RecGaussColoring.Main.B1w.dense_progress
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:30:14.59591+00:00
-- url     : https://prove2.me/theorems/d3a30351-24d4-54bd-b8eb-0e4c567b1e95
-- title:
--   Dense progress toward an $n^{\theta}$-coloring for $\delta(G)\ge n^{\beta}$ (fixed-gap form of KTY24, Theorem 1)
-- statement:
--   Fix real numbers $\beta,\theta$ with $\tfrac12<\beta<1$ and $\tfrac{1-\beta}{2}<\theta<1$. There are a constant $C>0$, a threshold $n_0$, and one deterministic polynomial-time algorithm (a program of the integer RAM `CongruencyTU`, with polynomial cost and register bit-length bounds fixed before the input) with the following property. On every $3$-colorable graph $G$ on $n\ge n_0$ vertices whose minimum degree satisfies $\delta(G)\ge n^{\beta}$, the algorithm makes Blum progress toward an $n^{\theta}$-coloring, i.e. it outputs one of:
--
--   1. (P1) an independent set $S$ with $n\le C\,n^{\theta}|S|$;
--   2. (P2) a nonempty independent set $S$ with $|N(S)|\le C\,n^{\theta}|S|$;
--   3. (P3) two distinct vertices $u\ne v$ that receive the same color in every proper $3$-coloring of $G$.
--
--   This is the dense half of the sparse–dense combination used in Appendix B to deduce Theorem 1.1: with $\beta=3(1+c)/(5+3c)$ one has $(1-\beta)/2=1/(5+3c)$, so for every fixed gap $\theta-(1-\beta)/2>0$ it is a consequence of KTY24's dense progress toward $n^{o(1)}\sqrt{n/\delta}$ colors.
--
--   **Formalization Note** The outputs use the tagged payloads of `IsProgress` (tag 1, 2 or 3) with $f=\texttt{softPower}\ \theta\ 0\ n=n^{\theta}$.
-- source:
--   Narang–Tang, STOC 2027 #295, Appendix B, Theorem B.1 (p. 26) and proof of Theorem 1.1; Kawarabayashi–Thorup–Yoneda, Better coloring of 3-colorable graphs, STOC 2024, arXiv:2406.00357, Theorem 1 (p. 2, proved as Theorem 16)

import Definitions.hex_5f.hex_b8.Def_RecGaussColoring_Main_Progress

open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace RecGaussColoring.Main.B1w

open RecGaussColoring.Main

/-- Dense progress in the fixed-gap form used by the proof of Theorem 1.1 (KTY24, Theorem 1):
for `1/2 < β < 1` and `(1-β)/2 < θ < 1`, one deterministic program makes progress toward an
`n^θ`-coloring on every 3-colorable graph with minimum degree at least `n^β` and `n ≥ n₀`. -/
theorem dense_progress (β θ : ℝ) (hβ : 1/2 < β) (hβ1 : β < 1) (hθ : (1-β)/2 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ,
      CongruencyTU.DetSolves encGraph graphSize (DenseDomain β n₀)
        (fun I out => IsProgress C (softPower θ 0 I.n) I out) := by sorry

end RecGaussColoring.Main.B1w
