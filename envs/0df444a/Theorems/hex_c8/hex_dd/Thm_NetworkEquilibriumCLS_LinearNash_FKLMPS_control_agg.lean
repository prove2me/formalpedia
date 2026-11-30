-- Prove2me | Theorems.hex_c8.hex_dd.Thm_NetworkEquilibriumCLS_LinearNash_FKLMPS_control_agg
-- name    : NetworkEquilibriumCLS.LinearNash.FKLMPS.control_agg
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:04:58.807736+00:00
-- url     : https://prove2.me/theorems/c8ddcac8-2275-46d1-8737-a70d4266a58e
-- title:
--   Equality gadget aggregation (FKLMPS Lemma 3): $Control = 1$ iff all $R_i=0$
-- statement:
--   **Aggregation of the equality gadgets** (FKLMPS, Appendix C.4, Figure 14 right part, second half of the proof of Lemma 3).
--
--   Let $G$ be a vertex-weighted graph (edge $\{u,v\}$ of weight $w_uw_v$) and $b$ a local max-cut. Let $C$ (the paper's $Control_B$) be a vertex of positive weight whose neighbours are exactly, and without repetition:
--
--   1. a constant-$1$ vertex $c_1$ (side `true`);
--   2. the outputs $R_1,\dots,R_k$ of the $k$ one-bit equality gadgets, each of weight $\rho$;
--   3. further vertices $O$ (in the paper: $NotControl_B$ and the first vertices of the leverage gadgets towards the control vertices $y,z$) of total weight less than $\rho$.
--
--   If $w_{c_1}+\rho=k\rho$ (the paper's constant of weight $(n-1)2^{9N}$ with $\rho=2^{9N}$), then
--
--   $$b(C)=1\iff b(R_1)=\dots=b(R_k)=0 .$$
--
--   Together with the one-bit equality gadget ($R_i=I_{i,B}\oplus T_{i,A}$) this gives the statement of Lemma 3: $Control_B=(I_B=T_A)$.
--
--   **Formalization Note.** Sides are Booleans and constants $0/1$ are the sides `false`/`true`; the conclusion is written `b C = Rs.all (fun r => !b r)`. The paper's condition "for $N$ large enough" is replaced by the explicit inequality $\sum_{o\in O}w_o<\rho$.
-- source:
--   Fotakis, Kandiros, Lianeas, Mouzakis, Patsilinakos, Skoulakis, Node Max-Cut and Computing Equilibria in Linear Weighted Congestion Games, arXiv:1911.08704v2 (https://arxiv.org/abs/1911.08704), Appendix C, Appendix C.4 'The Equality Gadget', Figure 14 (printed p. 41) and proof of Lemma 3, last paragraph (printed p. 42).

import Definitions.hex_7f.hex_20.Def_NetworkEquilibriumCLS_LinearNash_CutBias
import Definitions.hex_c8.hex_10.Def_NetworkEquilibriumCLS_LinearNash_NodeMaxCut
open Finset NetworkEquilibriumCLS.LinearNash

theorem NetworkEquilibriumCLS.LinearNash.FKLMPS.control_agg (G : NodeGraph) (b : Fin G.n → Bool) (hb : LocalMaxCut G.edgeW b)
    (C c1 : Fin G.n) (Rs Os : List (Fin G.n)) (ρ : ℕ)
    (hL : (c1 :: (Rs ++ Os)).Nodup)
    (hN : ∀ r, symW G.edgeW C r = if r ∈ c1 :: (Rs ++ Os) then G.wt C * G.wt r else 0)
    (hC : 0 < G.wt C) (hc1 : b c1 = true) (hRw : ∀ r ∈ Rs, G.wt r = ρ)
    (hc1w : G.wt c1 + ρ = Rs.length * ρ) (hO : (Os.map G.wt).sum < ρ) :
    b C = Rs.all (fun r => !b r) := by sorry
