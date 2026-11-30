-- Prove2me | Theorems.hex_98.hex_0a.Thm_MildHamilton_Main_comparator_of_cycle
-- name    : MildHamilton.Main.comparator_of_cycle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:59.801136+00:00
-- url     : https://prove2.me/theorems/980a7a80-0c28-59ae-88f7-c2e2e13ef51b
-- title:
--   Comparators from an even cycle with paired chords (cf. Lemma 4.5)
-- statement:
--   For every even $k\ge4$ there are four distinct positions $a_1,a_2,b_1,b_2$ on the cycle $c_0c_1\cdots c_{k-1}c_0$ and a perfect matching $P$ of the remaining $k-4$ positions with the following property. Let $r$ be a symmetric relation containing the edges $c_ic_{i+1}$ (indices mod $k$) of the cycle, with $c$ injective, and for each pair $e=\{u,v\}\in P$ let $Q_e$ be an $r$-path from $c_u$ to $c_v$, the interiors of these paths being pairwise disjoint and disjoint from the cycle. Then the cycle together with the paths $Q_e$ is a comparator, i.e. an $\{c_{a_1},c_{a_2}\},\{c_{b_1},c_{b_2}\}$-Hamilton-router of order 2.
--
--   This is Lemma 4.5 (property 2) in the form used in Lemma 4.7: the paths $Q_e$ are the subdivided pairing edges found by the connecting lemma, so their lengths are arbitrary.
-- source:
--   Muyesser, Hamiltonicity of mildly pseudorandom regular graphs, STOC 2027 submission #233, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/233.pdf, Lemma 4.5 and Claim 2, pp. 8-9

import Mathlib
import Definitions.hex_12.hex_08.Def_MildHamilton_Main_Router

namespace MildHamilton.Main

/-- Comparators from even cycles (cf. Lemma 4.5): for every even `k ≥ 4` there are distinct positions
`a1, a2, b1, b2` on the `k`-cycle and a perfect matching `P` of the remaining positions such that, for
every symmetric relation `r` containing the cycle `c 0 c 1 ⋯ c (k−1) c 0` and every family of `r`-paths
`Q e` joining the two ends of each pair `e ∈ P`, with interiors off the cycle and pairwise disjoint, the
cycle together with these paths is a `{c a1, c a2}, {c b1, c b2}`-comparator. -/
theorem comparator_of_cycle (k : ℕ) [NeZero k] (hk : Even k) (h4 : 4 ≤ k) :
    ∃ (P : Finset (Fin k × Fin k)) (a1 a2 b1 b2 : Fin k),
      a1 ≠ a2 ∧ a1 ≠ b1 ∧ a1 ≠ b2 ∧ a2 ≠ b1 ∧ a2 ≠ b2 ∧ b1 ≠ b2 ∧
      IsCyclePairing {a1, a2} {b1, b2} P ∧
      ∀ {V : Type*} [DecidableEq V] (r : V → V → Prop), (∀ x y, r x y → r y x) →
        ∀ (c : Fin k → V), Function.Injective c → (∀ i : Fin k, r (c i) (c (finRotate k i))) →
        ∀ Q : Fin k × Fin k → List V, (∀ e ∈ P, IsRPath r (c e.1) (c e.2) (Q e)) →
          (∀ e ∈ P, ∀ x ∈ interior (Q e), x ∉ Set.range c) →
          (∀ e ∈ P, ∀ e' ∈ P, e ≠ e' → List.Disjoint (interior (Q e)) (interior (Q e'))) →
          IsComparator r (Finset.univ.image c ∪ P.biUnion fun e => (Q e).toFinset)
            {c a1, c a2} {c b1, c b2} := by sorry

end MildHamilton.Main
