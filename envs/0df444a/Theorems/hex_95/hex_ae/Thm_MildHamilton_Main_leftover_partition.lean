-- Prove2me | Theorems.hex_95.hex_ae.Thm_MildHamilton_Main_leftover_partition
-- name    : MildHamilton.Main.leftover_partition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:07:39.329321+00:00
-- url     : https://prove2.me/theorems/95aec09b-e3c2-5365-96b6-67f1d21c380b
-- title:
--   Splitting the leftover set into $t$ parts of size $h$ with small degrees
-- statement:
--   Let $G$ be a graph on $n$ vertices, let $P\subseteq V(G)$ with $|P|=th$ for integers $t\ge1$, $h\ge0$, and let $\theta\ge2\log n+1$. Suppose that every vertex $v$ satisfies $7\,d_G(v,P)\le\theta t$. Then $P$ can be partitioned into sets $X_1,\dots,X_t$ of size $h$ such that
--   $$d_G(v,X_i)\le\theta\qquad\text{for every vertex } v \text{ and every } i\in[t].$$
--
--   In the proof of Theorem 1.3 (pp. 12-13) the vertices left outside the router and the used layers are split uniformly at random into the sets $X_i$, and "another hypergeometric concentration estimate" shows $d_G(v,X_i)$ is small for all $v$ and $i$; this lemma records that step.
-- source:
--   Muyesser, Hamiltonicity of mildly pseudorandom regular graphs, STOC 2027 submission #233, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/233.pdf, proof of Theorem 1.3, pp. 12-13 (the random sets X_1,...,X_t)

import Mathlib
import Definitions.hex_69.hex_7e.Def_MildHamilton_Main_Spectral
import Definitions.hex_8b.hex_99.Def_MildHamilton_Main_Assembly
import Definitions.hex_03.hex_19.Def_ExplicitExpanders_Attach_IsNDLambda

namespace MildHamilton.Main

/-- Splitting a leftover set `P` of size `t h` into `t` sets of size `h` so that every vertex has at
most `θ` neighbours in each part, when `θ` is at least seven times the mean `d(v, P)/t` and
`θ ≥ 2 log |V| + 1` (a uniformly random equipartition works). -/
theorem leftover_partition {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : Finset V) (t h : ℕ) (ht : 1 ≤ t) (hP : P.card = t * h) (θ : ℝ)
    (hθ : 2 * Real.log (Fintype.card V) + 1 ≤ θ)
    (hmean : ∀ v, 7 * (nbrCount G v P : ℝ) ≤ θ * t) :
    ∃ X : ℕ → Finset V, (∀ i ∈ Finset.Icc 1 t, X i ⊆ P ∧ (X i).card = h) ∧
      (∀ i ∈ Finset.Icc 1 t, ∀ j ∈ Finset.Icc 1 t, i ≠ j → Disjoint (X i) (X j)) ∧
      (Finset.Icc 1 t).biUnion X = P ∧
      ∀ v, ∀ i ∈ Finset.Icc 1 t, (nbrCount G v (X i) : ℝ) ≤ θ := by sorry

end MildHamilton.Main
