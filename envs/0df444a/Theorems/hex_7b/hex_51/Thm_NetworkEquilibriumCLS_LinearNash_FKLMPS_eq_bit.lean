-- Prove2me | Theorems.hex_7b.hex_51.Thm_NetworkEquilibriumCLS_LinearNash_FKLMPS_eq_bit
-- name    : NetworkEquilibriumCLS.LinearNash.FKLMPS.eq_bit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:59:03.345572+00:00
-- url     : https://prove2.me/theorems/7b5148bb-4140-4cb3-9d04-72730da02ebf
-- title:
--   Equality gadget for one bit (FKLMPS Figure 14, Lemma 3): $R=I\oplus T$
-- statement:
--   **Equality gadget for one bit** (FKLMPS, Appendix C.4, Figure 14 and the first part of the proof of Lemma 3).
--
--   The gadget compares an input bit $I$ (the paper's $I_{i,B}$) with a bit $T$ (the paper's $T_{i,A}$). It has internal vertices $e^1,\dots,e^5$ and an output $R$ (the paper's $R_{i,A}$), and constant-$0$ vertices $z_4,z_5,z_R$ (vertices on the side of the $0$ supervertex, encoded as side `false`). The edges at the internal vertices are exactly:
--
--   1. $e^1$: $I, e^2, e^4$;
--   2. $e^2$: $e^1, e^5$;
--   3. $e^3$: $T, e^5$;
--   4. $e^4$: $e^1, T, z_4, R$;
--   5. $e^5$: $e^2, e^3, z_5, R$;
--   6. $R$: $e^4, e^5, z_R, C$, where $C$ is the aggregating vertex (the paper's $Control_B$).
--
--   Assume the weight conditions satisfied by the paper's weights ($w_I=2^{105N}$, $w_{e^1}=w_T=2^{30N}$, $w_{e^2}=w_{e^3}=w_{z_4}=w_{z_5}=2^{20N}$, $w_{e^4}=w_{e^5}=w_{z_R}=2^{10N}$, $w_R=2^{9N}$, $w_C=2^{7N}$):
--
--   $$w_{e^2}+w_{e^4}<w_I,\quad w_{e^5}<w_{e^1},\quad w_{e^5}<w_T,\quad w_{e^1}=w_T,\quad w_R<w_{z_4},\quad w_{z_4}+w_R<w_{e^1}+w_T,$$
--   $$w_{e^2}=w_{e^3},\quad w_R<w_{z_5},\quad w_{z_5}+w_R<w_{e^2}+w_{e^3},\quad w_{e^4}=w_{e^5},\quad w_C<w_{z_R},\quad w_{z_R}+w_C<w_{e^4}+w_{e^5},$$
--
--   and that all internal vertices have positive weight. Then at every local max-cut
--
--   $$R = I\oplus T,$$
--
--   i.e. $R=0$ exactly when $I=T$.
--
--   This is the per-bit comparison used to decide whether the next best neighbour computed by one circuit has been written into the input of the other circuit; the outputs $R_i$ are then aggregated into $Control_B$.
--
--   **Deviation note.** The proof of Lemma 3 as printed speaks of biases of weight $2\cdot 2^{20N}$ on $R$, whereas in Figure 14 the vertices $e^4,e^5,z_R$ have weight $2^{10N}$. With the weights of Figure 14, in the unequal case $e^4$ and $e^5$ take opposite values and cancel, and $R$ follows the constant $z_R$, which dominates $C$; in the equal case $e^4=e^5=1$ and they dominate $z_R$ and $C$. The conclusion $R=I\oplus T$ is as in the paper. The lemma is stated with explicit weight inequalities instead of the concrete powers of $2^N$.
-- source:
--   Fotakis, Kandiros, Lianeas, Mouzakis, Patsilinakos, Skoulakis, Node Max-Cut and Computing Equilibria in Linear Weighted Congestion Games, arXiv:1911.08704v2 (https://arxiv.org/abs/1911.08704), Appendix C, Appendix C.4 'The Equality Gadget', Figure 14 (printed p. 41) and proof of Lemma 3 (printed p. 42).

import Definitions.hex_7f.hex_20.Def_NetworkEquilibriumCLS_LinearNash_CutBias
import Definitions.hex_c8.hex_10.Def_NetworkEquilibriumCLS_LinearNash_NodeMaxCut
open Finset NetworkEquilibriumCLS.LinearNash

theorem NetworkEquilibriumCLS.LinearNash.FKLMPS.eq_bit (G : NodeGraph) (b : Fin G.n → Bool) (hb : LocalMaxCut G.edgeW b)
    (I T e1 e2 e3 e4 e5 R z4 z5 zR C : Fin G.n)
    (d1 : [I, e2, e4].Nodup) (d2 : [e1, e5].Nodup) (d3 : [T, e5].Nodup)
    (d4 : [e1, T, z4, R].Nodup) (d5 : [e2, e3, z5, R].Nodup) (dR : [e4, e5, zR, C].Nodup)
    (hz4 : b z4 = false) (hz5 : b z5 = false) (hzR : b zR = false)
    (p1 : 0 < G.wt e1) (p2 : 0 < G.wt e2) (p3 : 0 < G.wt e3) (p4 : 0 < G.wt e4)
    (p5 : 0 < G.wt e5) (pR : 0 < G.wt R)
    (N1 : ∀ r, symW G.edgeW e1 r = if r ∈ [I, e2, e4] then G.wt e1 * G.wt r else 0)
    (N2 : ∀ r, symW G.edgeW e2 r = if r ∈ [e1, e5] then G.wt e2 * G.wt r else 0)
    (N3 : ∀ r, symW G.edgeW e3 r = if r ∈ [T, e5] then G.wt e3 * G.wt r else 0)
    (N4 : ∀ r, symW G.edgeW e4 r = if r ∈ [e1, T, z4, R] then G.wt e4 * G.wt r else 0)
    (N5 : ∀ r, symW G.edgeW e5 r = if r ∈ [e2, e3, z5, R] then G.wt e5 * G.wt r else 0)
    (NR : ∀ r, symW G.edgeW R r = if r ∈ [e4, e5, zR, C] then G.wt R * G.wt r else 0)
    (w1 : G.wt e2 + G.wt e4 < G.wt I) (w2 : G.wt e5 < G.wt e1) (w3 : G.wt e5 < G.wt T)
    (w4 : G.wt e1 = G.wt T) (w4' : G.wt R < G.wt z4) (w4'' : G.wt z4 + G.wt R < G.wt e1 + G.wt T)
    (w5 : G.wt e2 = G.wt e3) (w5' : G.wt R < G.wt z5)
    (w5'' : G.wt z5 + G.wt R < G.wt e2 + G.wt e3)
    (wR : G.wt e4 = G.wt e5) (wR' : G.wt C < G.wt zR)
    (wR'' : G.wt zR + G.wt C < G.wt e4 + G.wt e5) :
    b R = xor (b I) (b T) := by sorry
