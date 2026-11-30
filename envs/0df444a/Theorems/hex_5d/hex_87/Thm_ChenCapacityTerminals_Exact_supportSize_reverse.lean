-- Prove2me | Theorems.hex_5d.hex_87.Thm_ChenCapacityTerminals_Exact_supportSize_reverse
-- name    : ChenCapacityTerminals.Exact.supportSize_reverse
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T22:49:56.51488+00:00
-- url     : https://prove2.me/theorems/5d87312e-83e8-4f50-8fb1-50304740209e
-- title:
--   Reversing all arcs preserves the coalesced support size
-- statement:
--   For an integer input $G$ on vertices $\{0,\dots,n-1\}$ with raw arc list $E$, let $G^{\mathrm{rev}}$ have the same vertex count and the arc list obtained by swapping the tail and head of every record. The support size $s(G)=n+m$, where $m$ is the number of ordered pairs $(u,v)$ with $u\ne v$ whose total capacity from $u$ to $v$ is positive, satisfies
--
--   $$s(G^{\mathrm{rev}})=s(G).$$
--
--   Indeed $(u,v)\mapsto(v,u)$ is a bijection between the positive ordered pairs of $G$ and of $G^{\mathrm{rev}}$. The identity lets the two-orientation global reduction charge both rooted runs to the same support size $M$.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (STOC 2027 submission 665), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/665.pdf, Section 1 (global minimum entering shore from rooted runs on G and on the reversed graph G^rev).

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

theorem ChenCapacityTerminals.Exact.supportSize_reverse (G : IntegerInput) :
    supportSize ⟨G.n, G.arcs.map fun e => ⟨e.head, e.tail, e.capacity⟩⟩ = supportSize G := by sorry
