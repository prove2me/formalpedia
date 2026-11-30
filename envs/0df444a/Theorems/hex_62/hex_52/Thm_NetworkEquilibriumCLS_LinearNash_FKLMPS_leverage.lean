-- Prove2me | Theorems.hex_62.hex_52.Thm_NetworkEquilibriumCLS_LinearNash_FKLMPS_leverage
-- name    : NetworkEquilibriumCLS.LinearNash.FKLMPS.leverage
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:54:12.397611+00:00
-- url     : https://prove2.me/theorems/625271c3-10f2-4e8d-8e74-c4a9f8ee05b3
-- title:
--   Leverage gadget (FKLMPS Lemma 10): level values at a local max-cut
-- statement:
--   **Leverage gadget** (FKLMPS, Appendix C.2, Figure 7 and Lemma 10, in dominance form).
--
--   The leverage gadget from vertex $A$ to vertex $B$ has $x+1$ levels $i=0,\dots,x$; level $i$ has two *upper* vertices $U_{i,\top},U_{i,\bot}$ (the paper's $L_{i+1,1},L_{i+1,2}$) and two *lower* vertices $D_{i,\top},D_{i,\bot}$ (the paper's $L_{i+1,3},L_{i+1,4}$). $A$ is joined to $U_{0,k}$; each level is complete bipartite between its upper and lower pairs; $D_{i,k}$ is joined to $U_{i+1,k}$; and $D_{x,k}$ is joined to $B$. Let $b$ be a local max-cut of a weighted graph containing the gadget and assume the dominance inequalities of the gadget:
--
--   1. each $U_{0,k}$: its edge to $A$ outweighs all its other edges;
--   2. each $U_{i+1,k}$ ($i<x$): its edge to $D_{i,k}$ outweighs all its other edges;
--   3. each $D_{i,k}$ ($i\le x$): its edges to $U_{i,\top},U_{i,\bot}$ together outweigh all its other edges.
--
--   Then at every level $i\le x$,
--
--   $$b(U_{i,k})=\neg b(A),\qquad b(D_{i,k})=b(A)\qquad(k\in\{\top,\bot\}).$$
--
--   With the node weights of Figure 7 ($w(L_{i,1})=w(L_{i,2})=B/2^{x+2-i}+\epsilon$, $w(L_{i,3})=w(L_{i,4})=A/2^{i}-\epsilon$) the three dominance inequalities hold, and consequently $B$ receives, from its two gadget neighbours (both on $A$'s side), a bias of $2(A/2^{x+1}-\epsilon)$ towards $\neg b(A)$, while $A$ receives a bias of $2(B/2^{x+1}+\epsilon)$ towards keeping its own value; this is how a heavy vertex $A$ biases a much lighter vertex $B$ without being influenced by it.
--
--   **Deviation note.** Lemma 10 as printed says that $B$ experiences bias $w_A/2^{x}+2\epsilon$ towards the opposite value of $A$ and that $A$ experiences bias $w_B/2^{x}-2\epsilon$; with the weights of Figure 7 the exact amounts are $w_A/2^{x}-2\epsilon$ and $w_B/2^{x}+2\epsilon$ respectively (the signs of the $2\epsilon$ corrections are swapped; directions agree). The gadget has $x+1$ levels as stated in the text (the figure's last label $L_{x,\cdot}$ denotes level $x+1$). The present statement records the structural conclusion of the proof of Lemma 10 (the values of all gadget vertices), from which the bias on $B$ is read off.
-- source:
--   Fotakis, Kandiros, Lianeas, Mouzakis, Patsilinakos, Skoulakis, Node Max-Cut and Computing Equilibria in Linear Weighted Congestion Games, arXiv:1911.08704v2 (https://arxiv.org/abs/1911.08704), Appendix C, Appendix C.2 'The Leverage Gadget', Figure 7 (PDF p. 34) and Lemma 10 with its proof (printed pp. 33-34).

import Definitions.hex_7f.hex_20.Def_NetworkEquilibriumCLS_LinearNash_CutBias
import Definitions.hex_c8.hex_10.Def_NetworkEquilibriumCLS_LinearNash_NodeMaxCut
open Finset NetworkEquilibriumCLS.LinearNash

theorem NetworkEquilibriumCLS.LinearNash.FKLMPS.leverage {n : ℕ} (w : Fin n → Fin n → ℕ) (b : Fin n → Bool)
    (hb : LocalMaxCut w b) (x : ℕ) (A : Fin n) (U D : ℕ → Bool → Fin n)
    (hU0 : ∀ k, ∑ r ∈ ({A} : Finset (Fin n))ᶜ, symW w (U 0 k) r < symW w (U 0 k) A)
    (hU : ∀ i, i < x → ∀ k, ∑ r ∈ ({D i k} : Finset (Fin n))ᶜ, symW w (U (i + 1) k) r <
      symW w (U (i + 1) k) (D i k))
    (hD : ∀ i, i ≤ x → ∀ k, ∑ r ∈ ({U i true, U i false} : Finset (Fin n))ᶜ, symW w (D i k) r <
      ∑ r ∈ ({U i true, U i false} : Finset (Fin n)), symW w (D i k) r) :
    ∀ i, i ≤ x → ∀ k, b (U i k) = !b A ∧ b (D i k) = b A := by sorry
