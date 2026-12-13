-- Prove2me | Theorems.hex_89.hex_65.Thm_HollandLeinhardt_card_mul_pbarj_self_ne
-- name    : HollandLeinhardt.card_mul_pbarj_self_ne
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:29:18.503222+00:00
-- url     : https://prove2.me/theorems/89650b9e-4573-539e-b66b-95784f281c90
-- title:
--   Two different classes cannot occur on the same subgraph
-- statement:
--   Let $V$ be a finite set of $g$ nodes, $k \in \mathbb{N}$, and let $\mathrm{cls}(\omega, K)$ be the isomorphism class (in any type $\iota$) of the $k$-subgraph on the $k$-subset $K \subseteq V$ of a random digraph at outcome $\omega$, under a probability measure $\mu$, with every event $\{\mathrm{cls}(\cdot, K) = u\}$ measurable. Write $H_u$ for the number of $k$-subgraphs in class $u$ (`H`), $\bar p(u)$ for the average over all $k$-subsets $K$ of $P(\mathrm{cls}(K) = u)$ (`pbar`), and $\bar p_j(u, v)$ (formula 14.16) for the average, over the $\binom gk\binom{g-k}{k-j}\binom kj$ ordered pairs $(K, L)$ of $k$-subsets sharing $j$ nodes, of $P(\mathrm{cls}(K) = u,\ \mathrm{cls}(L) = v)$ (`pbarj`). No independence between arcs is assumed. If $u \ne v$, then the $j = k$ term vanishes:
--   $$\binom gk\binom{g-k}{0}\binom kk\,\bar p_k(u, v) = 0.$$
--
--   _Role:_ explains the $-\bar p(u)\bar p(v)$ term in formula (14.18).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/HollandLeinhardt/HollandLeinhardt/Theorem.lean#L179-L189

import Mathlib
import Definitions.hex_ff.hex_a3.Def_HL_Theorem

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)

theorem HollandLeinhardt.card_mul_pbarj_self_ne {u v : ι} (huv : u ≠ v) :
    ((Fintype.card V).choose k * (Fintype.card V - k).choose (k - k) * k.choose k : ℝ) *
      pbarj μ k cls k u v = 0 := by sorry
