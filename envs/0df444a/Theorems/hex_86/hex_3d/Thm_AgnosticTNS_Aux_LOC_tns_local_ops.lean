-- Prove2me | Theorems.hex_86.hex_3d.Thm_AgnosticTNS_Aux_LOC_tns_local_ops
-- name    : AgnosticTNS.Aux.LOC.tns_local_ops
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:43:09.639126+00:00
-- url     : https://prove2.me/theorems/863d2893-9d31-5d50-9241-5e71c5f08660
-- title:
--   $S_d(G,w)$ is closed under product operators $A_1\otimes\cdots\otimes A_n$ (normalised image)
-- statement:
--   Product operators preserve tensor network structure. This is the elementary fact behind "local linear maps cannot increase Schmidt rank" in the proof of Lemma 3.4 of Caro–McHugh–Strelchuk, at the level of the state classes of Definition 2.1.
--
--   Let $G=([n],E)$ be a graph with bond dimensions $w:E\to\mathbb N$, and let $|\psi\rangle\in S_d(G,w)$. Let $A_1,\dots,A_n$ be arbitrary $d\times d$ complex matrices. Consider
--   $$
--   |\psi'\rangle=(A_1\otimes\cdots\otimes A_n)|\psi\rangle,\qquad \psi'_{i_1,\dots,i_n}=\sum_{a\in[d]^n}\Bigl(\prod_{v}(A_v)_{i_v a_v}\Bigr)\psi_{a_1,\dots,a_n}.
--   $$
--   If $|\psi'\rangle$ is normalised, then $|\psi'\rangle\in S_d(G,w)$, with the same graph and the same bond dimensions.
--
--   Indeed, $A_v$ can be absorbed into the tensor at $v$, $\varphi'[v]_{i}=\sum_c(A_v)_{ic}\varphi[v]_c$. Hence single-site operations, including the postselection and compression maps when they act on single sites, never leave the tensor network class.
--
--   **Formalization Note** $S_d(G,w)$ is the platform definition `AgnosticTNS.TNS`. Normalisation of the image is a hypothesis, since $S_d(G,w)$ contains only unit vectors.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Definition 2.1 and Eq. (2.2), p.12; proof of Lemma 3.4 ('local linear maps cannot increase Schmidt rank'), p.20

import Mathlib
import Definitions.hex_02.hex_c6.Def_AgnosticTNS_TNS
open AgnosticTNS

namespace AgnosticTNS.Aux.LOC

theorem tns_local_ops {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n)) (w : G.edgeSet → ℕ)
    (ψ : (Fin n → Fin d) → ℂ) (hψ : ψ ∈ TNS d G w) (A : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (hn : ∑ x : Fin n → Fin d, ‖∑ a : Fin n → Fin d, (∏ v, A v (x v) (a v)) * ψ a‖ ^ 2 = 1) :
    (fun i => ∑ a : Fin n → Fin d, (∏ v, A v (i v) (a v)) * ψ a) ∈ TNS d G w := by sorry

end AgnosticTNS.Aux.LOC
