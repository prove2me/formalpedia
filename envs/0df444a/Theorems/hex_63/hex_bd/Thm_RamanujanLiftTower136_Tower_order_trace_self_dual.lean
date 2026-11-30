-- Prove2me | Theorems.hex_63.hex_bd.Thm_RamanujanLiftTower136_Tower_order_trace_self_dual
-- name    : RamanujanLiftTower136.Tower.order_trace_self_dual
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:29:25.371839+00:00
-- url     : https://prove2.me/theorems/63bd4c5e-8fc8-5c39-9bd8-5cedb4adf044
-- title:
--   Prop 3.1: the trace dual of $\mathcal O=\mathcal O_F\langle1,i,u,v\rangle$ is $\mathcal O$
-- statement:
--   This formalizes the key consequence of the unit trace discriminant in the proof of Proposition 3.1: the order $\mathcal O=\mathcal O_F\langle1,i,u,v\rangle$ of (3.7) is self-dual for the trace pairing $(x,y)\mapsto\operatorname{trd}(xy)$.
--
--   **Setting.** Let $b=(1,i,u,v)$ be the $\mathcal O_F$-basis of $\mathcal O$, with $u=(1+j)/2$ and $v=(i-r)/2+(k+rj)/6$. The Gram matrix $\big(\operatorname{trd}(b_sb_t)\big)_{s,t}$ has determinant $-1$.
--
--   **Statement.** Let $x\in D$ be such that
--   $$\operatorname{trd}(b_k\,x)\in\mathcal O_F\qquad(k=1,\dots,4).$$
--   Then $x\in\mathcal O$. In other words, the trace dual
--   $$\mathcal O^\sharp=\{x\in D:\operatorname{trd}(x\mathcal O)\subseteq\mathcal O_F\}$$
--   is contained in $\mathcal O$.
--
--   This is why a unit trace discriminant forces maximality. Any order $\mathcal O'\supseteq\mathcal O$ has integral reduced traces, so $\mathcal O'\subseteq\mathcal O^\sharp\subseteq\mathcal O$.
--
--   **Formalization Note** `orderBasis` is $(1,i,u,v)$ and `orderLattice` is its $\mathcal O_F$-span; integrality of $\operatorname{trd}(b_kx)$ is expressed as lying in the image of $\mathcal O_F\to F$.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 3.4, proof of Proposition 3.1: 'The matrix of the trace pairing (x, y) ↦ trd(xy) in this basis is ... det = −1. Thus its trace-discriminant ideal is the unit ideal. To see directly why this implies maximality ...'

import Definitions.hex_0d.hex_4f.Def_RamanujanLiftTower136_Tower_Arithmetic

namespace RamanujanLiftTower136.Tower
theorem order_trace_self_dual :
    ∀ x : D, (∀ k : Fin 4, ∃ z : OF, (z : F) = trd (orderBasis k * x)) → x ∈ orderLattice := by sorry
end RamanujanLiftTower136.Tower
