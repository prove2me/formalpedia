-- Prove2me | Theorems.hex_d4.hex_a6.Thm_RecGaussColoring_Main_B2R_combine_rand
-- name    : RecGaussColoring.Main.B2R.combine_rand
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:30:03.79269+00:00
-- url     : https://prove2.me/theorems/d4a60186-3429-502d-8a7a-df2266b6406b
-- title:
--   Progress combination, randomized form with rational $\beta$ (KT17, Proposition 17)
-- statement:
--   Let $0<\alpha<1$ and let $0<\beta<1$ be rational. Write $f_k(n)=n^{\alpha}(\log(n+2))^{k}$. Suppose that for some $k$, $C>0$ and $n_0$:
--
--   1. a randomized polynomial-time algorithm, on every $3$-colorable graph with $n\ge n_0$ vertices and maximum degree $\Delta(G)\le n^{\beta}$, outputs with probability at least $1-1/n$ an independent set $S$ with $n\le C f_k(n)|S|$ (progress of type P1);
--   2. a deterministic polynomial-time algorithm, on every $3$-colorable graph with $n\ge n_0$ vertices and minimum degree $\delta(G)\ge n^{\beta}$, makes Blum progress (P1, P2 or P3) toward $C f_k(n)$.
--
--   Then there are $k'$ and $C'>0$ and a randomized polynomial-time algorithm that properly colors every $3$-colorable $n$-vertex graph with at most
--
--   $$C' n^{\alpha}(\log(n+2))^{k'}$$
--
--   colors, with probability at least $1-1/n$.
--
--   This is the randomized half of Theorem B.2, the form in which the paper applies it (the sparse side is the SDP rounding of Theorem 1.5). Rationality of $\beta$ lets one fixed program compare degrees with $n^{\beta}$ exactly.
--
--   **Formalization Note** All algorithms are programs of the integer RAM `CongruencyTU` (`RandSolves`/`DetSolves`), with success probability measured over the coin strings.
-- source:
--   Narang–Tang, STOC 2027 #295, Appendix B, Theorem B.2 (p. 26); Kawarabayashi–Thorup, JACM 64(1) 2017, Proposition 17 (= KTY24 Lemma 7), proof in Kawarabayashi–Thorup arXiv:1205.1254 §8; Blum, JACM 41(3) 1994, Lemma 1

import Definitions.hex_5f.hex_b8.Def_RecGaussColoring_Main_Progress

open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace RecGaussColoring.Main.B2R

open RecGaussColoring.Main

/-- Progress combination (KT17 Proposition 17, proof of KT12 §8 and Blum's Lemma 1), randomized
form with a rational degree exponent `β`: randomized independent-set progress on sparse graphs
(`Δ ≤ n^β`, `n ≥ n₀`) and deterministic progress on dense graphs (`δ ≥ n^β`, `n ≥ n₀`), both
toward `C n^α log(n+2)^k`, yield a randomized algorithm coloring every 3-colorable graph with
`C' n^α log(n+2)^{k'}` colors with probability at least `1 - 1/n`. -/
theorem combine_rand (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβq : ∃ p q : ℕ, 0 < q ∧ β = (p : ℝ) / q) :
    (∃ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ,
      CongruencyTU.RandSolves encGraph graphSize (SparseDomain β n₀)
        graphSize (fun _ => True)
        (fun I out => IsProgressP1 C (softPower α k I.n) I out) ∧
      CongruencyTU.DetSolves encGraph graphSize (DenseDomain β n₀)
        (fun I out => IsProgress C (softPower α k I.n) I out)) →
    ∃ k' : ℕ, ∃ C' : ℝ, 0 < C' ∧
      CongruencyTU.RandSolves encGraph graphSize ThreeColorable graphSize (fun _ => True)
        (fun I out => GoodColoring I out (C' * softPower α k' I.n)) := by sorry

end RecGaussColoring.Main.B2R
