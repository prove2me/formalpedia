-- Prove2me | Theorems.hex_80.hex_b1.Thm_RamanujanLiftTower136_Tower_labels_normalized
-- name    : RamanujanLiftTower136.Tower.labels_normalized
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-29T08:24:50.651812+00:00
-- url     : https://prove2.me/theorems/80b13cc2-8071-5bbc-8e2d-7d73cfb22045
-- title:
--   Proposition 7.2 (correctness): the label list is one generator per sign class
-- statement:
--   This is the correctness part of Proposition 7.2: the explicit, sorted list of edge labels consists of exactly one representative of each sign class of norm generators.
--
--   Let $p\equiv 1\pmod{17}$ be prime, let $\pi_p=a+b\omega$ be the balanced totally positive generator of the prime $P_p$ of norm $p$ (Lemma 7.1), and let $E_0$ be the level-zero order with its fixed $\mathbb Z$-basis $B$ of equation (7.3). The label list $m^{(1)},\dots,m^{(d)}\in\mathbb Z^8$ consists of the coordinate vectors $m$ in the box (7.5), $|m_s|\le \lceil 21\,p^{1/4}\rceil$, with
--   $$
--   \operatorname{nrd}\Big(\sum_s m_s B_s\Big)=\pi_p
--   $$
--   and first nonzero coordinate positive, sorted lexicographically. Write $x_j=\sum_s m^{(j)}_sB_s$ for the $j$-th generator. Then:
--
--   1. there are exactly $d=p+1$ labels, and they are pairwise distinct;
--   2. every $x\in E_0$ with $\operatorname{nrd}(x)=\pi_p$ equals $\pm x_j$ for exactly one label $j$;
--   3. the reverse label $j^*$ satisfies $\bar x_j=\pm x_{j^*}$, and $j\mapsto j^*$ is an involution;
--   4. the list is strictly increasing in the lexicographic order.
--
--   This identifies the computed table of generators with the set $S_p$ of Lemma 4.1, so the graph's edge labels are exactly the $p+1$ arithmetic neighbor generators used in Proposition 4.2.
--
--   **Formalization Note** This is the predicate `normalizedGenerators p`, i.e. the second conjunct of `computing_generators`, stated without the Turing-machine running-time part `generatorsAlgorithm`.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission #136 source, ref/136.txt), Proposition 7.2 and Lemma 4.1, equations (7.3)-(7.5)

import Definitions.hex_37.hex_07.Def_RamanujanLiftTower136_Tower_Ideals

namespace RamanujanLiftTower136.Tower

theorem labels_normalized (p : ℕ) (hp : admissible p) : normalizedGenerators p := by sorry

end RamanujanLiftTower136.Tower
