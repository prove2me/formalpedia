-- Prove2me | Theorems.hex_6d.hex_d0.Thm_MaoLowDegree_Counterexample_tl_construction
-- name    : MaoLowDegree.Counterexample.tl_construction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:18:09.707489+00:00
-- url     : https://prove2.me/theorems/6dd06636-2e8e-403a-a2f1-d95edf13348c
-- title:
--   Tensor vertex vectors with no short linear dependencies
-- statement:
--   Fix $r\ge3$. There are constants $c>0$ and $M$ such that for all large $n$ there is tensor data $D$ with block size $m\le M(\lfloor\log_2 n\rfloor+1)$, dimension $K\le m^r$, and vertex vectors $v_1,\dots,v_n\in\mathbb F_2^K$ (each coordinate an $r$-linear form of the latent point of the vertex) such that every family of at most
--   $$2\,\big\lfloor c\,(\log_2 n)^{r-1}\big\rfloor$$
--   of the $v_i$ is linearly independent over $\mathbb F_2$.
--
--   This plays the role of Lemmas 2.2 and 2.4: a space of $r$-linear forms in which every nonzero form has exponentially small bias makes random evaluation vectors free of short zero sums.
-- source:
--   Mao, The Polynomial-Time Low-Degree Conjecture is False, STOC 2027 submission #509, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/509.pdf, Lemma 2.2 p.8 and Lemma 2.4 p.9

import Definitions.hex_14.hex_eb.Def_MaoLowDegree_TL_Spec
import Definitions.hex_6f.hex_04.Def_MaoLowDegree_TL_DSL

open Classical Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace MaoLowDegree.Counterexample

theorem tl_construction (r : ℕ) (hr : 3 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∀ᶠ n : ℕ in atTop, ∃ D : TData r n,
      D.m ≤ M * (Nat.log2 n + 1) ∧ D.K ≤ D.m ^ r ∧
      WiseIndependent D.vecs (2 * degreeThreshold r c n) := by sorry

end MaoLowDegree.Counterexample
