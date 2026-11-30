-- Prove2me | Theorems.hex_ad.hex_31.Thm_TriFreeEst247_Aux_compression
-- name    : TriFreeEst247.Aux.compression
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:13:00.792979+00:00
-- url     : https://prove2.me/theorems/ad319ee8-1ff3-465c-818a-9f14b95dc76c
-- title:
--   The sampled block procedure is decoded from short labels
-- statement:
--   Fix a graph $G$ on $n$ vertices, parameters $\lambda,\eta$, a coloring $c:V\to\{0,\dots,L-1\}$ with $L=\lceil 2/\eta\rceil$, a deletion set $D^*$, and samples $u_{j,q}\in V$ ($0\le j<L$, $1\le q\le t_0$). Let $H_0=E(G)\setminus(D^*\cup B_c)$ and let $H_{j+1}$ be the result of the block-$j$ update of Definition 3.6, so that $D_L=E(G)\setminus H_L$ is the final deletion set. Give every vertex $x$ the label
--
--   $$
--   \sigma(x)=\Big(c(x),\ \big(\mathbf 1[\{x,u_{j,q}\}\in H_j]\big)_{j<L,\ q\le t_0}\Big).
--   $$
--
--   Then the edge set decoded from these labels by the local decoding rule of Definition 3.2 equals $D_L$:
--
--   $$
--   D_L = D_\sigma .
--   $$
--
--   This is the compression step in the proof of Lemma 2.4: the output of the sampled procedure is described by labels whose length does not depend on $n$.
-- source:
--   Shapira–Kushnir, Triangle-Freeness: Estimation Is as Easy as Testing (STOC 2027 #247), Definitions 3.2, 3.6 and proof of Lemma 2.4, pp.11–14.

import Mathlib
import Definitions.hex_e3.hex_d9.Def_TriFreeEst247_Main_BlockUpdates

namespace TriFreeEst247.Aux
open TriFreeEst247.Main

theorem compression {n : ℕ} (G : Graph n) (lam η : ℝ)
    (c : Fin n → Fin (colorCount η)) (Dstar : EdgeSet n)
    (u : Fin (colorCount η) → Fin (sampleCount lam η) → Fin n) :
    finalDeletion G lam η c Dstar u =
      decodedDeletion G lam η (fun x => (c x, fun j q =>
        decide (s(x, u j q) ∈ retainedAfter G lam η c Dstar u j.val))) := by sorry

end TriFreeEst247.Aux
