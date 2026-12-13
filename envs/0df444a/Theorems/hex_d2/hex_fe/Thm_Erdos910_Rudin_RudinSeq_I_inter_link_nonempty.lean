-- Prove2me | Theorems.hex_d2.hex_fe.Thm_Erdos910_Rudin_RudinSeq_I_inter_link_nonempty
-- name    : Erdos910.Rudin.RudinSeq.I_inter_link_nonempty
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:24:46.214281+00:00
-- url     : https://prove2.me/theorems/d2feefb2-30d5-55ce-99ce-c1e4c2f8c5c6
-- title:
--   I meets every link
-- statement:
--   $Q$ is a sequence of chains $\Gamma_0, \Gamma_1, \dots$ with Rudin's properties 1.2 (1)–(5) (`RudinSeq`): each $\Gamma_{n+1}^*$ lies in the interior of $\Gamma_n^*$, its links refine those of $\Gamma_n$, and the chains have the cyclic types $(a,b,c), (b,c,a), (c,a,b), \dots$. Its continuum is $I = \bigcap_n \Gamma_n^*$. For every $n$ and every link $L$ of $\Gamma_n$,
--   $$I \cap L \ne \emptyset.$$
--
--   _Role:_ basic fact about Rudin's continuum.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Product.lean#L428-L438

import Mathlib
import Definitions.hex_ae.hex_59.Def_Rudin_Continuum_Product

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.RudinSeq
variable {E : Type} [MetricSpace E] (Q : RudinSeq E)

theorem Erdos910.Rudin.RudinSeq.I_inter_link_nonempty (n : ℕ) {i : ℕ} (hi : i < (Q.Γ n).len) :
    (Q.I ∩ (Q.Γ n).link i).Nonempty := by sorry
