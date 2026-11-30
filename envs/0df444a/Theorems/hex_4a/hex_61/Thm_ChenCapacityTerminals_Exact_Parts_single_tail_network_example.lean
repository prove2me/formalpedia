-- Prove2me | Theorems.hex_4a.hex_61.Thm_ChenCapacityTerminals_Exact_Parts_single_tail_network_example
-- name    : ChenCapacityTerminals.Exact.Parts.single_tail_network_example
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:13:04.613184+00:00
-- url     : https://prove2.me/theorems/4a613e7a-8954-5bb2-b468-f57f7d504e8c
-- title:
--   Section 2.1 example on networks: light singleton arcs, the reverse quotient edge, and why the test uses a single tail
-- statement:
--   This is the example of Section 2.1 of the source, stated with the mission's weight function $w(A,C)$ (total weight of arcs from $A$ to $C$) on explicit networks. The quotient-edge rule is: "Insert $A\to C$ for $A\ne C$ when one original vertex $u\in A$ satisfies $w(u,C)>\tau$ ... The sum in this test is over heads of arcs with the same tail. Replacing it by the total weight from $A$ would invalidate the charging argument below." The example reads: "suppose the threshold is five, $a$ and $b$ send six units to one another, $a$ sends six to $c$, and $c$ sends three to each of $a,b$. At the singleton stage the arcs out of $c$ are individually light. After $a,b$ merge, the six units sent by $c$ into $\{a,b\}$ give a reverse quotient edge in a further round. If the two contributions of three came from different tails on opposite sides of the unknown cut, only one contribution would cross into a fully contained target part."
--
--   Let $G$ have vertices $a=0$, $b=1$, $c=2$ and arcs $a\rightleftarrows b$ (six each way), $a\to c$ (six), $c\to a$ and $c\to b$ (three each). With $\tau=5$:
--   1. $w(a,\{b\}),\,w(b,\{a\}),\,w(a,\{c\})>5$, so these are quotient edges at the singleton stage;
--   2. $w(c,\{a\}),\,w(c,\{b\})\le5$, so the arcs out of $c$ are individually light;
--   3. $w(c,\{a,b\})=6>5$, the reverse quotient edge after $a,b$ merge.
--
--   Now let $G'$ split $c$ into two tails $c_1=2$ and $c_2=3$, with $c_1\to a$ and $c_2\to b$ of weight three (and $a\to c_1$, $a\to c_2$ of weight six). Then:
--   4. the part $\{c_1,c_2\}$ sends $w(\{c_1,c_2\},\{a,b\})=6>5$ into $\{a,b\}$, but each single tail sends only $3\le5$;
--   5. for the sink side $\{a,b,c_2\}$, which puts the two tails on opposite sides of the cut, only $w(V\setminus\{a,b,c_2\},\{a,b\})=3$ crosses into the contained part $\{a,b\}$.
--
--   So a part-level total would create a quotient edge whose weight need not cross the cut. That is why the test uses a single tail.
--
--   **Formalization Note.** $w$ is the mission's `weight`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2.1 (pp. 3-4): quotient-edge rule 'one original vertex u in A satisfies w(u, C) > tau ... Replacing it by the total weight from A would invalidate the charging argument' and the example 'suppose the threshold is five ... only one contribution would cross into a fully contained target part'.

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Parts

theorem single_tail_network_example :
    -- a = 0, b = 1, c = 2: a ⇄ b with six units each way, a → c with six, c → a and c → b with three
    let G : Network := ⟨{0, 1, 2},
      [⟨0, 1, 6⟩, ⟨1, 0, 6⟩, ⟨0, 2, 6⟩, ⟨2, 0, 3⟩, ⟨2, 1, 3⟩]⟩
    -- threshold τ = 5; the test uses w(u, C) for a single original tail u
    -- singleton stage: a ⇄ b and a → c are quotient edges, the arcs out of c are individually light
    (5 < weight G {0} {1} ∧ 5 < weight G {1} {0} ∧ 5 < weight G {0} {2}) ∧
    (weight G {2} {0} ≤ 5 ∧ weight G {2} {1} ≤ 5) ∧
    -- after a and b merge, the six units sent by c give the reverse quotient edge {c} → {a, b}
    5 < weight G {2} {0, 1} ∧
    -- variant: if the two contributions of three come from different tails c₁ = 2, c₂ = 3 ...
    let G' : Network := ⟨{0, 1, 2, 3},
      [⟨0, 1, 6⟩, ⟨1, 0, 6⟩, ⟨0, 2, 6⟩, ⟨0, 3, 6⟩, ⟨2, 0, 3⟩, ⟨3, 1, 3⟩]⟩
    -- ... the part {c₁, c₂} sends six into {a, b}, but no single tail exceeds the threshold ...
    5 < weight G' {2, 3} {0, 1} ∧ weight G' {2} {0, 1} ≤ 5 ∧ weight G' {3} {0, 1} ≤ 5 ∧
    -- ... and for a cut with the tails on opposite sides, only one contribution crosses into
    -- the contained target part {a, b}
    weight G' (G'.vertices \ {0, 1, 3}) {0, 1} = 3 := by sorry

end ChenCapacityTerminals.Exact.Parts
