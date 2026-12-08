-- Prove2me | Theorems.hex_89.hex_24.Thm_Prove2MeDandelionConnectivity_sharp_connectivity_sum
-- name    : Prove2MeDandelionConnectivity.sharp_connectivity_sum
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:33:03.075947+00:00
-- url     : https://prove2.me/theorems/89245d92-2d5b-5954-bee1-4d171dcd78e3
-- title:
--   Dandelion minimum among connected complementary pairs
-- statement:
--   At every order n≥4 and for every simple graph G with both G and its complement connected, the sum of second-smallest combinatorial Laplacian eigenvalues is at least the sum for the n-vertex dandelion and its complement. Equality holds exactly when G or its complement is a generalized dandelion. [Original source](https://arxiv.org/pdf/2201.04225) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/barrett-evans-hall-kempton-dandelion/CONNECTED-EXTENSION.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/barrett-evans-hall-kempton-dandelion/CONNECTED-REVIEW.md)
-- source:
--   Barrett, Evans, Hall and Kempton, arXiv:2201.04225, Conjecture 2 and Lemma 4.2, https://arxiv.org/pdf/2201.04225

import Definitions.hex_6f.hex_a2.Def_Prove2MeDandelionConnectivity

open Prove2MeDandelionConnectivity

open scoped BigOperators

theorem Prove2MeDandelionConnectivity.sharp_connectivity_sum (n : ℕ) (hn : 4 ≤ n) (G : SimpleGraph (Fin n))
    (hG : G.Connected) (hC : Gᶜ.Connected) :
    connectivitySum (by omega : 2 ≤ n) (dandelion n) ≤ connectivitySum (by omega : 2 ≤ n) G ∧
    (connectivitySum (by omega : 2 ≤ n) G = connectivitySum (by omega : 2 ≤ n) (dandelion n) ↔
      GeneralizedDandelion G ∨ GeneralizedDandelion Gᶜ) := by sorry
