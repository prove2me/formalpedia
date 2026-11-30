-- Prove2me | Theorems.hex_ae.hex_62.Thm_ChenCapacityTerminals_Exact_Parts_single_tail_example
-- name    : ChenCapacityTerminals.Exact.Parts.single_tail_example
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:53:01.625571+00:00
-- url     : https://prove2.me/theorems/ae6270cc-36d9-41cb-8381-3c1bf34f4f80
-- title:
--   Section 2.1 example: light arcs from $c$ become a reverse quotient edge after $a,b$ merge
-- statement:
--   This is the worked example of the single-tail witness rule in Section 2.1.
--
--   In a round, the quotient digraph $J$ on the current parts has an edge $A\to C$ ($A\ne C$) when a single original vertex $u\in A$ sends weight $w(u,C)>\tau$ into $C$. Take three vertices $a,b,c$ and threshold $\tau=5$. The arc weights are
--   $$w(a,b)=w(b,a)=6,\qquad w(a,c)=6,\qquad w(c,a)=w(c,b)=3,$$
--   and all other arc weights are $0$. Then:
--
--   1. **Singleton stage.** $\{a\}\to\{b\}$, $\{b\}\to\{a\}$ and $\{a\}\to\{c\}$ are quotient edges, but neither $\{c\}\to\{a\}$ nor $\{c\}\to\{b\}$ is.
--   2. **Light arcs.** Every arc out of $c$ is individually light: $w(c,v)\le 5$ for all $v$.
--   3. **After $a,b$ merge.** The six units sent by $c$ into $\{a,b\}$ give the reverse quotient edge $\{c\}\to\{a,b\}$.
--   4. **Further round.** $\{a,b\}\to\{c\}$ is also an edge, so the two parts lie in one strongly connected component.
--
--   In the paper: "suppose the threshold is five, $a$ and $b$ send six units to one another, $a$ sends six to $c$, and $c$ sends three to each of $a,b$. At the singleton stage the arcs out of $c$ are individually light. After $a,b$ merge, the six units sent by $c$ into $\{a,b\}$ give a reverse quotient edge in a further round."
--
--   **Formalization Note.** The vertices $a,b,c$ are `0, 1, 2 : Fin 3`, and the weights form an explicit matrix.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2.1, example paragraph: 'For example, suppose the threshold is five, a and b send six units to one another, a sends six to c, and c sends three to each of a, b ...'

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Parts

theorem single_tail_example :
    -- vertices a = 0, b = 1, c = 2; w u v = weight of the arc u → v; threshold τ = 5
    let w : Fin 3 → Fin 3 → ℕ := ![![0, 6, 6], ![6, 0, 0], ![3, 3, 0]]
    let τ : ℕ := 5
    -- quotient edge A → C: one original vertex u ∈ A sends more than τ into C
    let edge : Finset (Fin 3) → Finset (Fin 3) → Prop := fun A C =>
      ∃ u ∈ A, τ < C.sum fun v => w u v
    -- singleton stage: a ⇄ b and a → c are quotient edges, but c sends no quotient edge
    (edge {0} {1} ∧ edge {1} {0} ∧ edge {0} {2} ∧ ¬ edge {2} {0} ∧ ¬ edge {2} {1}) ∧
    -- each arc out of c is individually light
    (∀ v : Fin 3, w 2 v ≤ τ) ∧
    -- after a and b merge, the six units sent by c give the reverse quotient edge
    edge {2} {0, 1} ∧
    -- in that further round {a, b} → {c} is also a quotient edge, so the two parts form one SCC
    edge {0, 1} {2} := by sorry

end ChenCapacityTerminals.Exact.Parts
